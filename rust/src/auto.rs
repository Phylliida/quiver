//! The default decision mode `auto` (the reference's `decide(B, orders='auto')`, `_decide_auto`; write-up Section 7:
//! Theorem P, Corollary cor:Lambda, Lemmas lem:swap, lem:reject, lem:gset, Corollary cor:R2, Remark rem:auto; the
//! selection theorem of docs/moonshots/select with Lemma D of docs/moonshots/audit2).
//!
//! Pipeline, in order:
//! 1. NO filters: a vertex whose in- or out-neighbourhood has an oriented cycle ([Ne, Thm 4.4]); a mutation-cyclic
//!    3-vertex full subquiver (Beineke-Bruestle-Hille, [BMR]).
//! 2. YES fast path: unforking at Warkentin's points of return, then a best-first plateau search (mutation-path
//!    certificate).
//! 3. SELECT (polynomial-time class selection): one order of Lambda(B) from a linear system over Q on a chordless
//!    cycle basis plus Bellman-Ford (none => NO); its Coxeter type (none => NO; unit => finite search); the Perron rule
//!    for the classes O^+ and O^- (a zero of z, an orientation outside the flip class, or a failed sign test => NO,
//!    Theorem 1); descents at O^+ only over the 2n+1 grid values: n+1 stuck/zero outcomes => NO (Corollary R2), an
//!    obtuse chamber that is not a connected slice chamber => NO (R1'), else a certificate with the least m >= 0
//!    (Lemma gset); the late filters (step 6) after 4000 steps. Spectral data without the Schur-Cohn test.
//! 4. Only if SELECT is inconclusive (never observed): one linear order per class of Lambda(B); Lambda(B) empty => NO.
//! 5. Per class: wild orders with G(sigma) nonempty give 2n+1 descent tasks (one per grid value s).
//! 6. Interleaved round-robin over the tasks in chunks of 32 descent steps; an order is dropped after n+1 bad outcomes
//!    (stuck, zero, walk without certificate); n+1 stuck/zero outcomes at one order => NO (Corollary R2).
//!    After 4000 steps: 4-vertex full subquivers decided recursively (n >= 5); Coxeter-polynomial candidates (n <= 5).
//! 7. Finite search if some order is unit and beta <= 2; otherwise NO (Theorem D, Corollary 7.4).
//!
//! The order of all sign evaluations (and hence of all refinements of the shared isolating intervals) follows the
//! reference, so certificates normally agree with it exactly.

use crate::arith::*;
use crate::order::{Ctx, ExactOrder, OrderType};
use crate::quiver::*;
use crate::rho::Rho;
use crate::walk::{acyclic_from_gamma, certify_at, mutation_path, st_ok, walk, CVecCert, Descent, DescentKind};
use crate::{now_secs, py_tuple, Caps, Certificate, DecideResult};
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap, HashSet, VecDeque};

// =====================================================================================================================
// small combinatorial helpers
// =====================================================================================================================

/// all k-subsets of 0..n in lexicographic order (itertools.combinations(range(n), k))
pub fn combinations(n: usize, k: usize) -> Vec<Vec<usize>> {
    let mut out = vec![];
    if k > n {
        return out;
    }
    let mut c: Vec<usize> = (0..k).collect();
    loop {
        out.push(c.clone());
        // rightmost position that can still be increased
        let mut i = k;
        while i > 0 && c[i - 1] == n - k + i - 1 {
            i -= 1;
        }
        if i == 0 {
            return out;
        }
        c[i - 1] += 1;
        for j in i..k {
            c[j] = c[j - 1] + 1;
        }
    }
}

fn submatrix(b: &Mat, s: &[usize]) -> Mat {
    s.iter().map(|&i| s.iter().map(|&j| b[i][j].clone()).collect()).collect()
}

fn sum_abs(b: &Mat) -> Z {
    let mut s = Z::zero();
    for r in b {
        for x in r {
            s += x.abs();
        }
    }
    s
}

/// the full subquiver on `verts` is acyclic
fn acyclic_on(b: &Mat, verts: &[usize]) -> bool {
    let mut rem: Vec<usize> = verts.to_vec();
    while !rem.is_empty() {
        match rem.iter().position(|&v| rem.iter().all(|&w| !is_pos(&b[w][v]))) {
            None => return false,
            Some(p) => {
                rem.remove(p);
            }
        }
    }
    true
}

fn ins_outs(b: &Mat, v: usize) -> (Vec<usize>, Vec<usize>) {
    let n = b.len();
    ((0..n).filter(|&a| is_pos(&b[a][v])).collect(), (0..n).filter(|&c| is_pos(&b[v][c])).collect())
}

// =====================================================================================================================
// NO filters
// =====================================================================================================================

/// a vertex v whose in- or out-neighbourhood induces a quiver with an oriented cycle, or None. Such B is not
/// mutation-acyclic [Ne, Thm 4.4] (cf. Warkentin's thesis, Rem 2.2).
pub fn vortex_filter(b: &Mat) -> Option<usize> {
    for v in 0..b.len() {
        let (ins, outs) = ins_outs(b, v);
        if !acyclic_on(b, &ins) || !acyclic_on(b, &outs) {
            return Some(v);
        }
    }
    None
}

/// 3-vertex quiver mutation-cyclic? (Beineke-Bruestle-Hille: cyclic, all weights >= 2, Markov constant <= 4)
pub fn bbh_mutation_cyclic(b3: &Mat) -> bool {
    let (x, y, zz) = (&b3[0][1], &b3[1][2], &b3[2][0]);
    let all_pos = is_pos(x) && is_pos(y) && is_pos(zz);
    let all_neg = is_neg(x) && is_neg(y) && is_neg(zz);
    if !(all_pos || all_neg) {
        return false;
    }
    let (x, y, zz) = (x.abs(), y.abs(), zz.abs());
    let two = z(2);
    x >= two && y >= two && zz >= two && (&x * &x + &y * &y + &zz * &zz - &x * &y * &zz) <= z(4)
}

/// a full subquiver of size `k` that is not mutation-acyclic (then neither is B, by [BMR]) -> (vertices, how).
/// Size 3 uses the Beineke-Bruestle-Hille criterion; size 4 decides the subquivers recursively ('auto', no
/// certificate re-check, same caches).
pub fn subquiver_filter(b: &Mat, k: usize, ctx: &mut Ctx) -> Option<(Vec<usize>, &'static str)> {
    let n = b.len();
    if k >= n {
        return None;
    }
    for s in combinations(n, k) {
        let bs = submatrix(b, &s);
        if k == 3 {
            if bbh_mutation_cyclic(&bs) {
                return Some((s, "Markov triangle (BBH)"));
            }
        } else if is_connected(&bs) && !is_acyclic(&bs) {
            ctx.depth += 1;
            let r = decide_auto(&bs, ctx, None);
            ctx.depth -= 1;
            if r.answer == "NO" {
                return Some((s, "decided NO"));
            }
        }
    }
    None
}

// =====================================================================================================================
// YES fast path (docs/moonshots/forks)
// =====================================================================================================================

/// the point of return r if B is a fork in Warkentin's sense (Def 2.1 of his thesis), else None
pub fn fork_point(b: &Mat) -> Option<usize> {
    let n = b.len();
    let two = z(2);
    for i in 0..n {
        for j in 0..n {
            if i != j && b[i][j].abs() < two {
                return None;
            }
        }
    }
    for r in 0..n {
        let (ins, outs) = ins_outs(b, r);
        if ins.is_empty() || outs.is_empty() {
            continue;
        }
        let ok = ins.iter().all(|&i| outs.iter().all(|&j| b[j][i] > b[i][r] && b[j][i] > b[r][j]));
        if ok && acyclic_on(b, &ins) && acyclic_on(b, &outs) {
            return Some(r);
        }
    }
    None
}

/// unfork by mutating at points of return, then a best-first search through non-forks with max|b| at most that of
/// the unforked quiver -> (path, acyclic quiver) or None (inconclusive). Any path found is an explicit certificate.
pub fn combinatorial_yes(b: &Mat, budget: usize) -> Option<(Vec<usize>, Mat)> {
    let n = b.len();
    let mut path: Vec<usize> = vec![];
    let mut x = b.clone();
    let cap = sum_abs(b) + 10;
    while Z::from(path.len()) < cap {
        let r = match fork_point(&x) {
            None => break,
            Some(r) => r,
        };
        let x2 = mutate(&x, r);
        if fork_point(&x2) == Some(r) {
            return None; // a centre: every quiver in the class is a fork
        }
        x = x2;
        path.push(r);
    }
    let m = max_abs_entry(&x);
    let mut seen: HashSet<Mat> = HashSet::new();
    seen.insert(x.clone());
    // heap entries (sum |b|, tie-breaker, node); the tie-breakers are distinct, as in the reference's heap tuples
    let mut nodes: Vec<(Mat, Vec<usize>)> = vec![];
    let mut heap: BinaryHeap<Reverse<(Z, usize, usize)>> = BinaryHeap::new();
    heap.push(Reverse((sum_abs(&x), 0, 0)));
    nodes.push((x, vec![]));
    let mut cnt = 0usize;
    while cnt < budget {
        let idx = match heap.pop() {
            None => break,
            Some(Reverse((_, _, idx))) => idx,
        };
        cnt += 1;
        if is_acyclic(&nodes[idx].0) {
            let (y, p) = nodes.swap_remove(idx);
            path.extend(p);
            return Some((path, y));
        }
        for k in 0..n {
            let zq = mutate(&nodes[idx].0, k);
            if seen.contains(&zq) || max_abs_entry(&zq) > m || fork_point(&zq).is_some() {
                continue;
            }
            seen.insert(zq.clone());
            let mut p2 = nodes[idx].1.clone();
            p2.push(k);
            heap.push(Reverse((sum_abs(&zq), cnt * n + k + 1, nodes.len())));
            nodes.push((zq, p2));
        }
    }
    None
}

// =====================================================================================================================
// Lambda(B): linear orders whose closure is a totally proper cyclic ordering (Theorem P, Corollary cor:Lambda)
// =====================================================================================================================

/// chordless cycles (length >= 3) of the underlying simple graph, each as a vertex list in traversal order
pub fn chordless_cycles(b: &Mat) -> Vec<Vec<usize>> {
    let n = b.len();
    let adj: Vec<Vec<bool>> = (0..n).map(|i| (0..n).map(|j| !b[i][j].is_zero()).collect()).collect();
    let mut out = vec![];
    for k in 3..=n {
        for s in combinations(n, k) {
            if s.iter().any(|&a| s.iter().filter(|&&c| c != a && adj[a][c]).count() != 2) {
                continue;
            }
            let mut cyc = vec![s[0]];
            let mut prev: Option<usize> = None;
            while cyc.len() < k {
                let last = *cyc.last().unwrap();
                let nxt = s.iter().find(|&&c| adj[last][c] && Some(c) != prev && !cyc.contains(&c));
                match nxt {
                    None => break,
                    Some(&c) => {
                        prev = Some(last);
                        cyc.push(c);
                    }
                }
            }
            if cyc.len() == k && adj[*cyc.last().unwrap()][cyc[0]] {
                out.push(cyc);
            }
        }
    }
    out
}

/// order in Lambda(B) (for the given cycles): every chordless cycle has winding number 1 (oriented, traversed along
/// its arrows) or 0. `order` may list only some vertices (those of the cycles tested).
pub fn in_lambda(b: &Mat, order: &[usize], cycles: &[Vec<usize>]) -> bool {
    let n = b.len();
    let mut pos = vec![usize::MAX; n];
    for (i, &v) in order.iter().enumerate() {
        pos[v] = i;
    }
    for cyc in cycles {
        let k = cyc.len();
        let mut w: i64 = 0;
        let (mut fwd, mut bwd) = (true, true);
        for i in 0..k {
            let (a, c) = (cyc[i], cyc[(i + 1) % k]);
            let x = &b[a][c];
            if is_pos(x) && pos[a] > pos[c] {
                w += 1;
            }
            if is_neg(x) && pos[a] < pos[c] {
                w -= 1;
            }
            fwd &= is_pos(x);
            bwd &= is_neg(x);
        }
        let want = if fwd {
            1
        } else if bwd {
            -1
        } else {
            0
        };
        if w != want {
            return false;
        }
    }
    true
}

/// the acyclic orientation an order induces (the set of arrows v - w with v before w), as a bitset over pairs
fn orientation_key(b: &Mat, lam: &[usize]) -> Vec<u64> {
    let n = b.len();
    let mut pos = vec![0usize; n];
    for (i, &v) in lam.iter().enumerate() {
        pos[v] = i;
    }
    let mut key = vec![0u64; (n * n + 63) / 64];
    for v in 0..n {
        for w in 0..n {
            if !b[v][w].is_zero() && pos[v] < pos[w] {
                let t = v * n + w;
                key[t / 64] |= 1 << (t % 64);
            }
        }
    }
    key
}

/// one order in Lambda(B), or None: insert vertices one at a time into a cyclic order, pruning as soon as a chordless
/// cycle with all its vertices placed has the wrong winding number (it depends only on their cyclic order)
fn lambda_element(b: &Mat, cycles: &[Vec<usize>]) -> Option<Vec<usize>> {
    let n = b.len();
    let mut order: Vec<usize> = vec![];
    let mut seen = vec![false; n];
    let mut queue: std::collections::VecDeque<usize> = [0usize].into_iter().collect();
    while order.len() < n {
        // BFS order, so that cycles close early
        if queue.is_empty() {
            queue.push_back((0..n).find(|&v| !seen[v]).unwrap());
        }
        let v = queue.pop_front().unwrap();
        if seen[v] {
            continue;
        }
        seen[v] = true;
        order.push(v);
        for w in 0..n {
            if !b[v][w].is_zero() && !seen[w] {
                queue.push_back(w);
            }
        }
    }
    let mut idx = vec![0usize; n];
    for (i, &v) in order.iter().enumerate() {
        idx[v] = i;
    }
    let closes: Vec<Vec<&Vec<usize>>> = (0..n)
        .map(|k| cycles.iter().filter(|c| c.contains(&order[k]) && c.iter().all(|&x| idx[x] <= k)).collect())
        .collect();
    fn rec(b: &Mat, order: &[usize], closes: &[Vec<&Vec<usize>>], k: usize, cyc: Vec<usize>) -> Option<Vec<usize>> {
        let n = order.len();
        if k == n {
            return Some(cyc);
        }
        let v = order[k];
        for pos in 1..=cyc.len() {
            let mut c2 = cyc.clone();
            c2.insert(pos, v);
            let ok = closes[k].iter().all(|c| {
                let sub: Vec<usize> = c2.iter().cloned().filter(|x| c.contains(x)).collect();
                in_lambda(b, &sub, std::slice::from_ref(*c))
            });
            if ok {
                if let Some(r) = rec(b, order, closes, k + 1, c2) {
                    return Some(r);
                }
            }
        }
        None
    }
    rec(b, &order, &closes, 1, vec![order[0]])
}

/// one linear order from each class of Lambda(B) under exchanges of adjacent vertices not joined by an arrow (a class
/// = the acyclic orientation the order induces), sorted. Empty iff B has no totally proper cyclic ordering.
/// n <= 8: all (n-1)! cyclic orders; larger n: one element by pruned insertion, the rest by source-to-sink flips
/// (complete by Pretzel 1986: acyclic orientations with the same circulation around every cycle are flip-connected).
pub fn lambda_classes(b: &Mat) -> Vec<Vec<usize>> {
    let n = b.len();
    let cycles = chordless_cycles(b);
    let mut seen: HashMap<Vec<u64>, Vec<usize>> = HashMap::new();
    if n <= 8 {
        for rest in Perms::of((1..n).collect()) {
            let mut o = vec![0usize];
            o.extend(rest);
            if !in_lambda(b, &o, &cycles) {
                continue;
            }
            for r in 0..n {
                let mut lam = o[r..].to_vec();
                lam.extend_from_slice(&o[..r]);
                seen.entry(orientation_key(b, &lam)).or_insert(lam);
            }
        }
    } else {
        let lam0 = match lambda_element(b, &cycles) {
            None => return vec![],
            Some(l) => l,
        };
        seen.insert(orientation_key(b, &lam0), lam0.clone());
        let mut stack = vec![lam0];
        while let Some(lam) = stack.pop() {
            let mut pos = vec![0usize; n];
            for (i, &v) in lam.iter().enumerate() {
                pos[v] = i;
            }
            for &x in &lam {
                // x a source of the orientation: no neighbour before it
                if (0..n).all(|w| b[x][w].is_zero() || pos[w] > pos[x]) {
                    let mut new: Vec<usize> = lam.iter().cloned().filter(|&v| v != x).collect();
                    new.push(x);
                    let key = orientation_key(b, &new);
                    if !seen.contains_key(&key) {
                        seen.insert(key, new.clone());
                        stack.push(new);
                    }
                }
            }
        }
    }
    let mut out: Vec<Vec<usize>> = seen.into_values().collect();
    out.sort();
    out
}

// =====================================================================================================================
// G(sigma) (Lemma lem:gset) and the Coxeter-polynomial candidates (Lemma candidate)
// =====================================================================================================================

/// CPython 3.12's list.sort for short lists (count_run, then binary insertion), with the same sequence of
/// comparisons `lt(x, y)` (x < y); the comparisons decide signs in Q(rho), so their order fixes the refinement levels
fn py_sort(v: &mut Vec<usize>, mut lt: impl FnMut(usize, usize) -> bool) {
    let n = v.len();
    if n < 2 {
        return;
    }
    let mut r = 2;
    if lt(v[1], v[0]) {
        while r < n && lt(v[r], v[r - 1]) {
            r += 1;
        }
        v[..r].reverse();
    } else {
        while r < n && !lt(v[r], v[r - 1]) {
            r += 1;
        }
    }
    for st in r..n {
        let pivot = v[st];
        let (mut l, mut rr) = (0usize, st);
        loop {
            let p = l + ((rr - l) >> 1);
            if lt(pivot, v[p]) {
                rr = p;
            } else {
                l = p + 1;
            }
            if l >= rr {
                break;
            }
        }
        v.remove(st);
        v.insert(l, pivot);
    }
}

/// G(sigma) != empty, where G(sigma) = {theta > 0 : eps(theta) has no zero and StOk(U, +-eps(theta))} and
/// eps_k(theta) = sgn(theta lam_+(e_k) + lam_-(e_k)). An order with G(sigma) empty never certifies (Theorem W(a)).
pub fn g_set_nonempty(od: &ExactOrder) -> bool {
    let n = od.n;
    let rc = od.rho_rc();
    let mut rg = rc.borrow_mut();
    let r: &mut Rho = &mut rg;
    let (lp, lm) = (&od.lp, &od.lm);
    let sp: Vec<i32> = lp.iter().map(|x| r.sign(x)).collect();
    let sm: Vec<i32> = lm.iter().map(|x| r.sign(x)).collect();
    if sp.contains(&0) || sm.contains(&0) {
        return false;
    }
    // breakpoints theta_k = -lam_-(e_k)/lam_+(e_k) > 0
    let mut pos: Vec<usize> = (0..n).filter(|&k| sp[k] != sm[k]).collect();
    let cmp = |r: &mut Rho, a: usize, b: usize| -> i32 {
        r.sign(&psub(&pmul(&lm[b], &lp[a]), &pmul(&lm[a], &lp[b]))) * sp[a] * sp[b]
    };
    py_sort(&mut pos, |a, b| cmp(r, a, b) < 0);
    let mut groups: Vec<Vec<usize>> = vec![];
    for &k in &pos {
        let same = match groups.last() {
            Some(g) => cmp(r, g[0], k) == 0,
            None => false,
        };
        if same {
            groups.last_mut().unwrap().push(k);
        } else {
            groups.push(vec![k]);
        }
    }
    let in_pos: Vec<bool> = (0..n).map(|k| pos.contains(&k)).collect();
    let mut below = vec![false; n];
    for i in 0..=groups.len() {
        if i > 0 {
            for &k in &groups[i - 1] {
                below[k] = true;
            }
        }
        let eps: Vec<i32> = (0..n).map(|k| if !in_pos[k] || below[k] { sp[k] } else { -sp[k] }).collect();
        let neg: Vec<i32> = eps.iter().map(|e| -e).collect();
        if st_ok(&od.u, &eps) || st_ok(&od.u, &neg) {
            return true;
        }
    }
    false
}

/// connected acyclic quivers with Coxeter polynomial f (Lemma candidate), by branch and bound on Neville's formula
/// M_Q = n - a_1 = sum_{i<j} b_ij P_ij (P = (I - N)^-1, topological labels) -> list of upper tuples, or None if the
/// node budget runs out (then the filter is inconclusive). The search uses checked i128 arithmetic; an overflow (or
/// M_Q too large for the budget to suffice) also gives None.
pub fn coxeter_candidates(f: &[Z], node_budget: usize) -> Option<Vec<Vec<Z>>> {
    let n = f.len() - 1;
    let mval_z = Z::from(n as u64) - &f[n - 1];
    // the first pair alone has floor(sqrt(M)) + 1 children, so the budget is exceeded when M >= budget^2
    let limit = Z::from(node_budget as u64) * Z::from(node_budget as u64);
    if mval_z >= limit {
        return None;
    }
    let mval: i128 = i128::try_from(&mval_z).ok()?;
    let pts: [i64; 5] = [1, -1, 2, -2, 3];
    let vals: Vec<Z> = pts
        .iter()
        .map(|&x| {
            let mut acc = Z::zero();
            for c in f.iter().rev() {
                acc = acc * x + c;
            }
            acc
        })
        .collect();
    let mut pairs = vec![];
    for j in 1..n {
        for i in (0..j).rev() {
            pairs.push((i, j));
        }
    }
    struct S<'a> {
        n: usize,
        f: &'a [Z],
        pts: [i64; 5],
        vals: Vec<Z>,
        pairs: Vec<(usize, usize)>,
        b: Vec<Vec<i128>>,
        p: Vec<Vec<i128>>,
        out: Vec<Vec<Z>>,
        nodes: usize,
        budget: usize,
        mval: i128,
    }
    impl<'a> S<'a> {
        fn test(&self) -> bool {
            let n = self.n;
            let bq: Mat = (0..n)
                .map(|i| {
                    (0..n)
                        .map(|j| {
                            if i == j {
                                Z::zero()
                            } else if i < j {
                                Z::from(self.b[i][j])
                            } else {
                                -Z::from(self.b[j][i])
                            }
                        })
                        .collect()
                })
                .collect();
            if !is_connected(&bq) {
                return false;
            }
            let order: Vec<usize> = (0..n).collect();
            let u = companion(&bq, &order);
            for (x, v) in self.pts.iter().zip(self.vals.iter()) {
                let m: Mat = (0..n).map(|i| (0..n).map(|j| &u[i][j] * *x + &u[j][i]).collect()).collect();
                if det(&m) != *v {
                    return false;
                }
            }
            fl_adjugate(&coxeter(&u)).0 == self.f
        }
        /// Err(()) when the node budget runs out or the arithmetic overflows
        fn rec(&mut self, idx: usize, msum: i128) -> Result<(), ()> {
            self.nodes += 1;
            if self.nodes > self.budget {
                return Err(());
            }
            if idx == self.pairs.len() {
                if msum == self.mval && self.test() {
                    let n = self.n;
                    let t: Vec<Z> = (0..n).flat_map(|i| (i + 1..n).map(move |j| (i, j))).map(|(i, j)| Z::from(self.b[i][j])).collect();
                    self.out.push(t);
                }
                return Ok(());
            }
            let (i, j) = self.pairs[idx];
            let mut base: i128 = 0;
            for k in i + 1..j {
                base = base.checked_add(self.p[i][k].checked_mul(self.b[k][j]).ok_or(())?).ok_or(())?;
            }
            let mut w: i128 = 0;
            loop {
                let wb = w.checked_add(base).ok_or(())?;
                let t = msum.checked_add(w.checked_mul(wb).ok_or(())?).ok_or(())?;
                if t > self.mval {
                    break;
                }
                self.b[i][j] = w;
                self.p[i][j] = wb;
                self.rec(idx + 1, t)?;
                w += 1;
            }
            self.b[i][j] = 0;
            self.p[i][j] = 0;
            Ok(())
        }
    }
    let mut st = S {
        n,
        f,
        pts,
        vals,
        pairs,
        b: vec![vec![0; n]; n],
        p: (0..n).map(|i| (0..n).map(|j| (i == j) as i128).collect()).collect(),
        out: vec![],
        nodes: 0,
        budget: node_budget,
        mval,
    };
    match st.rec(0, 0) {
        Ok(()) => Some(st.out),
        Err(()) => None,
    }
}

// =====================================================================================================================
// SELECT: polynomial-time selection of the class (write-up Section 7; docs/moonshots/select, audit2)
// =====================================================================================================================

/// BFS tree of the underlying graph from vertex 0 -> (parent, vertices in BFS order)
fn bfs_tree(b: &Mat) -> (Vec<Option<usize>>, Vec<usize>) {
    let n = b.len();
    let mut par: Vec<Option<usize>> = vec![None; n];
    let mut seen = vec![false; n];
    seen[0] = true;
    let mut order = vec![0usize];
    let mut q: VecDeque<usize> = [0usize].into_iter().collect();
    while let Some(x) = q.pop_front() {
        for y in 0..n {
            if !b[x][y].is_zero() && !seen[y] {
                seen[y] = true;
                par[y] = Some(x);
                q.push_back(y);
                order.push(y);
            }
        }
    }
    (par, order)
}

/// vectors over GF(2) as bitsets
type Bits = Vec<u64>;

fn bits_top(v: &Bits) -> Option<usize> {
    (0..v.len()).rev().find(|&w| v[w] != 0).map(|w| 64 * w + 63 - v[w].leading_zeros() as usize)
}

/// the family is linearly independent over GF(2) (Gaussian elimination on the leading bit)
fn gf2_independent(vs: &[Bits]) -> bool {
    let mut piv: HashMap<usize, Bits> = HashMap::new();
    for v in vs {
        let mut r = v.clone();
        loop {
            match bits_top(&r) {
                None => return false,
                Some(t) => match piv.get(&t) {
                    Some(p) => {
                        for (x, y) in r.iter_mut().zip(p.iter()) {
                            *x ^= *y;
                        }
                    }
                    None => {
                        piv.insert(t, r);
                        break;
                    }
                },
            }
        }
    }
    true
}

/// a basis of the cycle space over GF(2) consisting of chordless cycles (B connected): the fundamental cycles of a
/// BFS tree, each repeatedly replaced by a strictly shorter chordless half that keeps the family independent
pub fn chordless_cycle_basis(b: &Mat) -> Vec<Vec<usize>> {
    let n = b.len();
    let (par, order) = bfs_tree(b);
    let mut depth = vec![0usize; n];
    for &v in &order[1..] {
        depth[v] = depth[par[v].unwrap()] + 1;
    }
    let tree_path = |a: usize, c: usize| -> Vec<usize> {
        let (mut pa, mut pb) = (vec![a], vec![c]);
        while pa.last() != pb.last() {
            let (la, lb) = (*pa.last().unwrap(), *pb.last().unwrap());
            if depth[la] >= depth[lb] {
                pa.push(par[la].unwrap());
            } else {
                pb.push(par[lb].unwrap());
            }
        }
        pb.pop();
        pa.extend(pb.into_iter().rev());
        pa
    };
    let mut eidx = vec![vec![usize::MAX; n]; n];
    let mut edges: Vec<(usize, usize)> = vec![];
    for a in 0..n {
        for c in a + 1..n {
            if !b[a][c].is_zero() {
                eidx[a][c] = edges.len();
                eidx[c][a] = edges.len();
                edges.push((a, c));
            }
        }
    }
    let words = (edges.len() + 63) / 64;
    let vec_of = |cyc: &[usize]| -> Bits {
        let mut v = vec![0u64; words];
        let k = cyc.len();
        for i in 0..k {
            let e = eidx[cyc[i]][cyc[(i + 1) % k]];
            v[e / 64] ^= 1 << (e % 64);
        }
        v
    };
    let mut fam: Vec<Vec<usize>> =
        edges.iter().filter(|&&(a, c)| par[c] != Some(a) && par[a] != Some(c)).map(|&(a, c)| tree_path(a, c)).collect();
    let mut vecs: Vec<Bits> = fam.iter().map(|c| vec_of(c)).collect();
    for idx in 0..fam.len() {
        loop {
            let cyc = fam[idx].clone();
            let k = cyc.len();
            let mut chord: Option<(usize, usize)> = None;
            'find: for i in 0..k {
                for j in i + 2..k {
                    if (i, j) != (0, k - 1) && !b[cyc[i]][cyc[j]].is_zero() {
                        chord = Some((i, j));
                        break 'find;
                    }
                }
            }
            let (i, j) = match chord {
                None => break,
                Some(c) => c,
            };
            let h1: Vec<usize> = cyc[i..=j].to_vec();
            let mut h2: Vec<usize> = cyc[j..].to_vec();
            h2.extend_from_slice(&cyc[..=i]);
            vecs[idx] = vec_of(&h1);
            if gf2_independent(&vecs) {
                fam[idx] = h1;
            } else {
                vecs[idx] = vec_of(&h2);
                fam[idx] = h2;
            }
        }
    }
    fam
}

/// a linear order whose closure has winding number 1 on every oriented and 0 on every non-oriented chordless cycle,
/// found in polynomial time (audit2 fix 5; [FN, Thm 2.16] as difference constraints), B connected -> order, or None,
/// which proves Lambda(B) empty. Integer cochain k (zero on a BFS tree) with the target windings on a chordless
/// GF(2)-basis, solved exactly over Q (non-integral => None); then integers Y with 1 <= Y_v - Y_u + N k_e <= N - 1 on
/// every arrow e = u -> v (N = n + 1) by Bellman-Ford (same constraint order as the reference), sorted by (Y mod N, v).
pub fn winding_order(b: &Mat) -> Option<Vec<usize>> {
    let n = b.len();
    let (par, _) = bfs_tree(b);
    let arrows: Vec<(usize, usize)> =
        (0..n).flat_map(|u| (0..n).map(move |v| (u, v))).filter(|&(u, v)| is_pos(&b[u][v])).collect();
    let mut col = vec![vec![usize::MAX; n]; n];
    let mut m = 0usize;
    for &(u, v) in &arrows {
        if par[v] != Some(u) && par[u] != Some(v) {
            col[u][v] = m;
            m += 1;
        }
    }
    // rows of the integer system (entries, right-hand side last)
    let mut rows: Vec<Vec<Z>> = vec![];
    for cyc in chordless_cycle_basis(b) {
        let k = cyc.len();
        let mut r = vec![Z::zero(); m + 1];
        let (mut fwd, mut bwd) = (true, true);
        for i in 0..k {
            let (a, c) = (cyc[i], cyc[(i + 1) % k]);
            if is_pos(&b[a][c]) && col[a][c] != usize::MAX {
                r[col[a][c]] += 1;
            } else if is_neg(&b[a][c]) && col[c][a] != usize::MAX {
                r[col[c][a]] -= 1;
            }
            fwd &= is_pos(&b[a][c]);
            bwd &= is_neg(&b[a][c]);
        }
        r[m] = z(if fwd {
            1
        } else if bwd {
            -1
        } else {
            0
        });
        rows.push(r);
    }
    // exact Gauss-Jordan (the matrix is invertible over Q, so the solution is unique): fraction-free row operations,
    // each row divided by the gcd of its entries
    for c in 0..m {
        let p = (c..m).find(|&i| !rows[i][c].is_zero()).expect("winding_order: singular system (StopIteration)");
        rows.swap(c, p);
        let pr = rows[c].clone();
        for i in 0..m {
            if i != c && !rows[i][c].is_zero() {
                let f = rows[i][c].clone();
                let mut g = Z::zero();
                for (x, y) in rows[i].iter_mut().zip(pr.iter()) {
                    *x = &*x * &pr[c] - &f * y;
                    g = g.gcd(x);
                }
                if !g.is_zero() && !g.is_one() {
                    for x in rows[i].iter_mut() {
                        *x = &*x / &g;
                    }
                }
            }
        }
    }
    let mut kc: Vec<Z> = Vec::with_capacity(m);
    for c in 0..m {
        let (q, r) = rows[c][m].div_rem(&rows[c][c]);
        if !r.is_zero() {
            return None;
        }
        kc.push(q);
    }
    let nn = Z::from(n as u64 + 1);
    let mut cons: Vec<(usize, usize, Z)> = vec![]; // Y_v <= Y_u + w
    for &(u, v) in &arrows {
        let ke = if col[u][v] != usize::MAX { kc[col[u][v]].clone() } else { Z::zero() };
        cons.push((u, v, &nn * (Z::one() - &ke) - 1));
        cons.push((v, u, &nn * &ke - 1));
    }
    let mut y = vec![Z::zero(); n];
    for it in 0..=n {
        let mut changed = false;
        for (u, v, w) in &cons {
            let t = &y[*u] + w;
            if t < y[*v] {
                y[*v] = t;
                changed = true;
            }
        }
        if !changed {
            break;
        }
        if it == n {
            return None; // a negative cycle: no order has these windings
        }
    }
    let mut out: Vec<usize> = (0..n).collect();
    out.sort_by_key(|&v| (y[v].mod_floor(&nn), v));
    Some(out)
}

/// the acyclic orientation induced by a linear order: o[x][y] iff x - y is an edge and x comes before y
pub fn orientation(b: &Mat, order: &[usize]) -> Vec<Vec<bool>> {
    let n = b.len();
    let mut pos = vec![0usize; n];
    for (i, &v) in order.iter().enumerate() {
        pos[v] = i;
    }
    (0..n).map(|x| (0..n).map(|y| !b[x][y].is_zero() && pos[x] < pos[y]).collect()).collect()
}

/// the lexicographically smallest linear order inducing the acyclic orientation o, or None if o has a cycle
pub fn linear_extension(o: &[Vec<bool>]) -> Option<Vec<usize>> {
    let n = o.len();
    let mut indeg: Vec<usize> = (0..n).map(|y| (0..n).filter(|&x| o[x][y]).count()).collect();
    let mut h: BinaryHeap<Reverse<usize>> = (0..n).filter(|&v| indeg[v] == 0).map(Reverse).collect();
    let mut res = vec![];
    while let Some(Reverse(v)) = h.pop() {
        res.push(v);
        for c in 0..n {
            if o[v][c] {
                indeg[c] -= 1;
                if indeg[c] == 0 {
                    h.push(Reverse(c));
                }
            }
        }
    }
    if res.len() == n {
        Some(res)
    } else {
        None
    }
}

/// k with k(x) - k(y) in {0, 1} on the arrows x -> y of O0 and O = O0 with the arrows where it is 1 reversed, i.e. O
/// is in the source-to-sink flip class of O0 (B connected); None if there is no such k
pub fn flip_potential(b: &Mat, o0: &[Vec<bool>], o: &[Vec<bool>]) -> Option<Vec<i64>> {
    let n = b.len();
    let mut k: Vec<Option<i64>> = vec![None; n];
    k[0] = Some(0);
    let mut st = vec![0usize];
    while let Some(x) = st.pop() {
        let kx = k[x].unwrap();
        for y in 0..n {
            if b[x][y].is_zero() {
                continue;
            }
            let ky = if o0[x][y] { kx - if o[x][y] { 0 } else { 1 } } else { kx + if o[y][x] { 0 } else { 1 } };
            match k[y] {
                Some(v) => {
                    if v != ky {
                        return None;
                    }
                }
                None => {
                    k[y] = Some(ky);
                    st.push(y);
                }
            }
        }
    }
    k.into_iter().collect()
}

/// exact z^+ and z^- in vertex coordinates (polynomials in rho, reduced): z^{+-} = X^{-T} lam_{+-}, X the companion
/// of the orientation of od in vertex labels; z^{+-} spans ker(X + rho^{+-1} X^T)
pub fn perron_vectors(od: &ExactOrder) -> [Vec<Poly>; 2] {
    let n = od.n;
    let uit = transpose(&inv_unitri(&od.u));
    let rc = od.rho_rc();
    let r = rc.borrow();
    let mk = |lam: &[Poly]| -> Vec<Poly> {
        let mut zv: Vec<Poly> = vec![vec![]; n];
        for a in 0..n {
            zv[od.order[a]] = r.reduce(&lin(&uit[a], lam));
        }
        zv
    };
    [mk(&od.lp), mk(&od.lm)]
}

/// the lam sign test at od: StOk(U, +-sgn lam(e_k)), sgn lam without zeros
pub fn sign_test(od: &ExactOrder, lam: &[Poly]) -> bool {
    let rc = od.rho_rc();
    let mut r = rc.borrow_mut();
    let sg: Vec<i32> = lam.iter().map(|p| r.sign(p)).collect();
    drop(r);
    let neg: Vec<i32> = sg.iter().map(|x| -x).collect();
    !sg.contains(&0) && (st_ok(&od.u, &sg) || st_ok(&od.u, &neg))
}

/// certify at od in the obtuse slice chamber G with the least m >= 0 that works (m <= m_max; Lemma gset: Certify
/// succeeds at m iff theta rho^(2m) lies in G(sigma)) -> (m, C, eps) or None
pub fn certify_tail(od: &mut ExactOrder, g: &Mat, m_max: i64) -> Option<(i64, Mat, Vec<i32>)> {
    let gi = int_inverse(g)?;
    let ms: Vec<i64> = (0..=m_max).collect();
    certify_at(od, &gi, &ms)
}

/// the expensive NO filters, run once a decision takes long: mutation-cyclic 4-vertex full subquivers (n >= 5) and
/// Coxeter-polynomial candidates (n <= 5) -> reason or None
fn late_filters(b: &Mat, f: &[Z], ctx: &mut Ctx) -> Option<String> {
    let n = b.len();
    if n >= 5 {
        let _t = crate::prof::timer("subquiver4");
        if let Some((s, how)) = subquiver_filter(b, 4, ctx) {
            return Some(format!("full subquiver on {} is not mutation-acyclic ({}; [BMR])", crate::fmt_list(&s), how));
        }
    }
    if n <= 5 {
        let _t = crate::prof::timer("coxeter_candidates");
        if let Some(c) = coxeter_candidates(f, 300000) {
            if c.is_empty() {
                return Some("no connected acyclic quiver has the Coxeter polynomial of Lambda(B) (Lemma candidate)".into());
            }
        }
    }
    None
}

/// decision of SELECT: (answer, reason, certificate)
type Decision = (&'static str, String, Option<Certificate>);

/// SELECT (the reference's _select): one order of Lambda(B) in polynomial time, the Perron rule for the classes O^+
/// and O^- (Theorem 1), then descents at O^+ only. -> a decision, or None if inconclusive (a certificate search that
/// should never fail, or the caps); the caller then falls back to the class search. `st` = (tasks, steps).
fn select(b: &Mat, ctx: &mut Ctx, st: &mut [u64; 2], caps: &std::rc::Rc<Caps>, progress: &mut AutoProgress) -> Option<Decision> {
    let n = b.len();
    let beta = max_abs_entry(b);
    let no = |why: String| -> Option<Decision> { Some(("NO", why, None)) };
    let lam0 = {
        let _t = crate::prof::timer("winding_order");
        winding_order(b)
    };
    let lam0 = match lam0 {
        None => return no("Lambda(B) is empty: no totally proper cyclic ordering (Theorem P, [Ne, FN])".into()),
        Some(l) => l,
    };
    let o0 = orientation(b, &lam0);
    let od0 = {
        let _t = crate::prof::timer("order_new");
        ExactOrder::new_dom(b, &linear_extension(&o0).expect("acyclic orientation"), ctx, false)
    };
    match od0.typ {
        OrderType::None => return no("the Coxeter matrix of Lambda(B) has no suitable real eigenvalue > 1 (H5)".into()),
        OrderType::Unit => {
            if beta > z(2) {
                return no("the Coxeter polynomial of Lambda(B) is cyclotomic but some |b_ij| > 2 (finite mutation type)".into());
            }
            let fs = {
                let _t = crate::prof::timer("finite_search");
                crate::finite_search(b)
            };
            if let Some((path, acyclic)) = fs {
                let why = "finite mutation class with an acyclic quiver".to_string();
                return Some(("YES", why, Some(Certificate::MutationPath { path, acyclic })));
            }
            return no("the Coxeter polynomial of Lambda(B) is cyclotomic and the finite mutation class has no acyclic quiver".into());
        }
        OrderType::Wild => {}
    }
    let mut sel: Vec<ExactOrder> = vec![];
    for (tag, zi) in [("+", 0usize), ("-", 1usize)] {
        let zv = perron_vectors(&od0);
        let s: Vec<i32> = {
            let rc = od0.rho_rc();
            let mut r = rc.borrow_mut();
            zv[zi].iter().map(|p| r.sign(p)).collect()
        };
        if s.contains(&0) {
            return no(format!("Perron rule {}: z has a zero coordinate (Theorem 1)", tag));
        }
        let o: Vec<Vec<bool>> =
            (0..n).map(|x| (0..n).map(|y| (o0[x][y] && s[x] == s[y]) || (o0[y][x] && s[x] != s[y])).collect()).collect();
        if flip_potential(b, &o0, &o).is_none() {
            return no(format!("Perron rule {}: the orientation is not in the flip class (Theorem 1)", tag));
        }
        let od = {
            let _t = crate::prof::timer("order_new");
            ExactOrder::new_dom(b, &linear_extension(&o).expect("flip class orientations are acyclic"), ctx, false)
        };
        // the reference reads od.lp / od.lm without checking the type (an AttributeError if the spectral type of the
        // selected order were 'unit' or 'none'; it has the Coxeter polynomial of od0, so this does not happen)
        assert!(od.r.is_some(), "SELECT: the selected order has no lam (reference: AttributeError)");
        let ok = if zi == 0 { sign_test(&od, &od.lp) } else { sign_test(&od, &od.lm) };
        if !ok {
            return no(format!("Perron rule {}: the selected class fails its sign test (Theorem 1)", tag));
        }
        sel.push(od);
    }
    sel.truncate(1);
    let mut od = sel.pop().unwrap();
    let grid = {
        let _t = crate::prof::timer("grid");
        od.grid(ctx)
    };
    let total = grid.len();
    let mut tasks: Vec<(Q, Descent)> = grid.into_iter().map(|s| (s.clone(), Descent::new(&s, caps))).collect();
    let mut stuckzero = 0usize;
    let mut late_done = false;
    let order_str = py_tuple(&od.order);
    while !tasks.is_empty() {
        let mut nxt: Vec<(Q, Descent)> = Vec::with_capacity(tasks.len());
        for (s, mut d) in tasks.into_iter() {
            let end = {
                let _t = crate::prof::timer("task");
                d.run(&mut od, Some(CHUNK))
            };
            let (kind, g) = match end {
                None => {
                    st[1] += CHUNK;
                    nxt.push((s, d));
                    continue;
                }
                Some(e) => e,
            };
            st[0] += 1;
            match kind {
                DescentKind::Stuck | DescentKind::Zero => {
                    stuckzero += 1;
                    if stuckzero == n + 1 {
                        return no(format!(
                            "n+1 values of s end stuck or at a zero height at the selected order {} (Corollary R2)",
                            order_str
                        ));
                    }
                }
                DescentKind::Obtuse => {
                    let aq = acyclic_from_gamma(&od.u, &g);
                    let (b0, pi) = match aq {
                        Some((b0, pi)) if is_connected(&b0) => (b0, pi),
                        _ => {
                            return no(format!(
                                "an obtuse chamber at the selected order {} is not a connected slice chamber (R1')",
                                order_str
                            ))
                        }
                    };
                    let ce = {
                        let _t = crate::prof::timer("certify_tail");
                        certify_tail(&mut od, &g, 400)
                    };
                    let (m, c, eps) = ce?; // never happens (Lemma certexists); fall back
                    let v: Mat = (0..n).map(|k| (0..n).map(|x| c[k][pi[x]].clone()).collect()).collect();
                    let mut cert = CVecCert {
                        order: od.order.clone(),
                        acyclic: b0,
                        c_vectors: v,
                        m,
                        signs: eps,
                        gamma: g,
                        pi,
                        s: s.to_string_py(),
                        path: vec![],
                        path_end: vec![],
                    };
                    let _t = crate::prof::timer("mutation_path");
                    match mutation_path(b, &cert.order, &cert.c_vectors) {
                        Ok((path, end)) => {
                            cert.path = path;
                            cert.path_end = end;
                        }
                        Err(e) => panic!("{}", e),
                    }
                    let why = format!("certificate at the selected order {}, s = {}, m = {}", order_str, s.to_string_py(), m);
                    return Some(("YES", why, Some(Certificate::CVectors(cert))));
                }
                DescentKind::Cap => {}
            }
        }
        tasks = nxt;
        if let Some(p) = progress.as_mut() {
            p(st[0] as usize, total);
        }
        if !tasks.is_empty() && !late_done && st[1] >= late_filters_after() {
            late_done = true;
            let f = od.f.clone();
            if let Some(why) = late_filters(b, &f, ctx) {
                return no(why);
            }
        }
    }
    None // only if every descent hit the caps
}

// =====================================================================================================================
// the scheduler
// =====================================================================================================================

/// outcome of one (order, s) task: certificate, bad (stuck / zero / walk without certificate), or cap
enum TaskEnd {
    Cert(CVecCert),
    Bad(&'static str),
    Cap,
}

struct Task {
    cls: usize,
    od: usize,
    s: Q,
    descent: Descent,
}

impl Task {
    /// the reference's next() on the _order_task generator: descent in chunks, then the axis walk
    fn advance(&mut self, od: &mut ExactOrder, chunk: u64) -> Option<TaskEnd> {
        let (kind, g) = self.descent.run(od, Some(chunk))?;
        Some(match kind {
            DescentKind::Cap => TaskEnd::Cap,
            DescentKind::Stuck => TaskEnd::Bad("stuck"),
            DescentKind::Zero => TaskEnd::Bad("zero"),
            DescentKind::Obtuse => match walk(od, &g, &self.s) {
                Some(c) => TaskEnd::Cert(c),
                None => TaskEnd::Bad("walk"),
            },
        })
    }
}

thread_local! {
    /// test knobs: (MA_AUTO_SKIP, MA_AUTO_LATE) from the environment (native), or set by `set_test_knobs` (WASM tests)
    static KNOBS: std::cell::RefCell<(String, u64)> = std::cell::RefCell::new((
        std::env::var("MA_AUTO_SKIP").unwrap_or_default(),
        std::env::var("MA_AUTO_LATE").ok().and_then(|v| v.parse().ok()).unwrap_or(4000),
    ));
}

/// set the test knobs (for the WebAssembly tests, which have no environment): `skip` as in MA_AUTO_SKIP, `late` as in
/// MA_AUTO_LATE (None: 4000)
pub fn set_test_knobs(skip: &str, late: Option<u64>) {
    KNOBS.with(|k| *k.borrow_mut() = (skip.to_string(), late.unwrap_or(4000)));
}

/// test knob: MA_AUTO_SKIP=vortex,sub3,comb skips the named early filters, so that tests reach SELECT, the c-vector
/// certificates and the late filters; adding `select` skips SELECT, so the class search runs (tests/run_py_auto.py
/// monkeypatches the same steps)
fn skip(name: &str) -> bool {
    KNOBS.with(|k| k.borrow().0.split(',').any(|x| x == name))
}

/// test knob: MA_AUTO_LATE=N runs the late filters after N instead of 4000 descent steps
fn late_filters_after() -> u64 {
    KNOBS.with(|k| k.borrow().1)
}

const CHUNK: u64 = 32;
const STAT_NAMES: [&str; 9] = ["select", "classes", "unit", "none", "wild", "G_empty", "tasks", "rejected_orders", "steps"];

/// progress callback for auto: (finished or dropped tasks, total tasks)
pub type AutoProgress<'a> = Option<&'a mut dyn FnMut(usize, usize)>;

/// `_decide_auto` of the reference for a connected, non-acyclic quiver B: filters, the combinatorial YES path, then
/// SELECT; if SELECT is inconclusive (never observed), the class search (one order per class of Lambda(B))
pub fn decide_auto(b: &Mat, ctx: &mut Ctx, mut progress: AutoProgress) -> DecideResult {
    let t0 = now_secs();
    let n = b.len();
    let beta = max_abs_entry(b);
    let done = |ans: &'static str, why: String, cert: Option<Certificate>, stats: Vec<(&'static str, u64)>| DecideResult {
        answer: ans,
        reason: why,
        certificate: cert,
        components: None,
        stats,
        seconds: now_secs() - t0,
        verified: None,
    };
    // SELECT path stats: select = 1, tasks (finished descents), steps
    let sel_stats = |t: &[u64; 2]| vec![("select", 1u64), ("tasks", t[0]), ("steps", t[1])];
    let mut sst = [0u64; 2];
    let fmt_list = |v: &[usize]| crate::fmt_list(v);
    if let Some(v) = if skip("vortex") { None } else { vortex_filter(b) } {
        let why = format!("the in- or out-neighbourhood of vertex {} has an oriented cycle ([Ne, Thm 4.4])", v);
        return done("NO", why, None, sel_stats(&sst));
    }
    let sub3 = {
        let _t = crate::prof::timer("filters");
        if skip("sub3") {
            None
        } else {
            subquiver_filter(b, 3, ctx)
        }
    };
    if let Some((s, how)) = sub3 {
        let why = format!("full subquiver on {} is not mutation-acyclic ({}; [BMR])", fmt_list(&s), how);
        return done("NO", why, None, sel_stats(&sst));
    }
    let fy = {
        let _t = crate::prof::timer("combinatorial_yes");
        if skip("comb") {
            None
        } else {
            combinatorial_yes(b, 400)
        }
    };
    if let Some((path, acyclic)) = fy {
        let why = "mutation sequence to an acyclic quiver (unforking + plateau search)".to_string();
        return done("YES", why, Some(Certificate::MutationPath { path, acyclic }), sel_stats(&sst));
    }
    let caps = std::rc::Rc::new(Caps::new(n, &beta));
    // test knob MA_AUTO_SKIP=select: straight to the fallback (run_py_auto.py monkeypatches _select the same way)
    if !skip("select") {
        if let Some((ans, why, cert)) = select(b, ctx, &mut sst, &caps, &mut progress) {
            return done(ans, why, cert, sel_stats(&sst));
        }
    }
    // fallback: the class search (stats: select = 0, then the class-search counters)
    let mut st = [0u64; 9];
    let stats_of = |st: &[u64; 9]| STAT_NAMES.iter().zip(st.iter()).map(|(k, v)| (*k, *v)).collect::<Vec<_>>();
    let cls = {
        let _t = crate::prof::timer("lambda_classes");
        lambda_classes(b)
    };
    st[1] = cls.len() as u64;
    if cls.is_empty() {
        return done("NO", "Lambda(B) is empty: no totally proper cyclic ordering (Theorem P, [Ne])".into(), None, stats_of(&st));
    }
    let mut unit = false;
    let mut ods: Vec<ExactOrder> = vec![];
    let mut tasks: Vec<Task> = vec![];
    let mut bad = vec![0usize; cls.len()];
    let mut stuckzero = vec![0usize; cls.len()];
    for (ci, o) in cls.iter().enumerate() {
        let mut od = {
            let _t = crate::prof::timer("order_new");
            ExactOrder::new(b, o, ctx)
        };
        match od.typ {
            OrderType::Unit => {
                st[2] += 1;
                unit = true;
                continue;
            }
            OrderType::None => {
                st[3] += 1;
                continue;
            }
            OrderType::Wild => st[4] += 1,
        }
        if !g_set_nonempty(&od) {
            st[5] += 1; // never certifies (Theorem W(a))
            continue;
        }
        let grid = {
            let _t = crate::prof::timer("grid");
            od.grid(ctx)
        };
        for s in grid {
            tasks.push(Task { cls: ci, od: ods.len(), descent: Descent::new(&s, &caps), s });
            st[6] += 1;
        }
        ods.push(od);
    }
    let total = tasks.len();
    let mut late_done = false;
    while !tasks.is_empty() {
        let mut nxt: Vec<Task> = Vec::with_capacity(tasks.len());
        for mut t in tasks.into_iter() {
            if bad[t.cls] > n {
                continue; // order already rejected (n+1 rule)
            }
            let end = {
                let _t = crate::prof::timer("task");
                t.advance(&mut ods[t.od], CHUNK)
            };
            match end {
                None => {
                    st[8] += CHUNK;
                    nxt.push(t);
                }
                Some(TaskEnd::Cert(mut cert)) => {
                    let _t = crate::prof::timer("mutation_path");
                    match mutation_path(b, &cert.order, &cert.c_vectors) {
                        Ok((path, end)) => {
                            cert.path = path;
                            cert.path_end = end;
                        }
                        Err(e) => panic!("{}", e),
                    }
                    let why = format!("certificate at order {}, s = {}", py_tuple(&ods[t.od].order), t.s.to_string_py());
                    return done("YES", why, Some(Certificate::CVectors(cert)), stats_of(&st));
                }
                Some(TaskEnd::Bad(why)) => {
                    bad[t.cls] += 1;
                    if bad[t.cls] == n + 1 {
                        st[7] += 1;
                    }
                    if why == "stuck" || why == "zero" {
                        // one-class NO rule (write-up Corollary cor:R2)
                        stuckzero[t.cls] += 1;
                        if stuckzero[t.cls] == n + 1 {
                            let why = format!(
                                "n+1 values of s end stuck or at a zero height at order {} (Corollary R2)",
                                py_tuple(&ods[t.od].order)
                            );
                            return done("NO", why, None, stats_of(&st));
                        }
                    }
                }
                Some(TaskEnd::Cap) => {}
            }
        }
        tasks = nxt.into_iter().filter(|t| bad[t.cls] <= n).collect();
        if let Some(p) = progress.as_mut() {
            p(total - tasks.len(), total);
        }
        if !tasks.is_empty() && !late_done && st[8] >= late_filters_after() {
            late_done = true;
            let f = fl_adjugate(&coxeter(&companion(b, &cls[0]))).0;
            if let Some(why) = late_filters(b, &f, ctx) {
                return done("NO", why, None, stats_of(&st));
            }
        }
    }
    if unit && beta <= z(2) {
        let fs = {
            let _t = crate::prof::timer("finite_search");
            crate::finite_search(b)
        };
        if let Some((path, acyclic)) = fs {
            let why = "finite mutation class with an acyclic quiver".to_string();
            return done("YES", why, Some(Certificate::MutationPath { path, acyclic }), stats_of(&st));
        }
    }
    done("NO", "no class of Lambda(B) gives a certificate (Theorem D, Corollary 7.4)".into(), None, stats_of(&st))
}
