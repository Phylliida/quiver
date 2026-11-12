//! The default decision mode `auto` (the reference's `decide(B, orders='auto')`, `_decide_auto`; write-up Section 7:
//! Theorem P, Corollary cor:Lambda, Lemmas lem:swap, lem:reject, lem:gset, Corollary cor:R2, Remark rem:auto).
//!
//! Pipeline, in order:
//! 1. NO filters: a vertex whose in- or out-neighbourhood has an oriented cycle ([Ne, Thm 4.4]); a mutation-cyclic
//!    3-vertex full subquiver (Beineke-Bruestle-Hille, [BMR]).
//! 2. YES fast path: unforking at Warkentin's points of return, then a best-first plateau search (mutation-path
//!    certificate).
//! 3. One linear order per class of Lambda(B); Lambda(B) empty => NO.
//! 4. Per class: wild orders with G(sigma) nonempty give 2n+1 descent tasks (one per grid value s).
//! 5. Interleaved round-robin over the tasks in chunks of 32 descent steps; an order is dropped after n+1 bad outcomes
//!    (stuck, zero, walk without certificate); n+1 stuck/zero outcomes at one order => NO (Corollary R2).
//! 6. After 4000 steps: 4-vertex full subquivers decided recursively (n >= 5); Coxeter-polynomial candidates (n <= 5).
//! 7. Finite search if some order is unit and beta <= 2; otherwise NO (Theorem D, Corollary 7.4).
//!
//! The order of all sign evaluations (and hence of all refinements of the shared isolating intervals) follows the
//! reference, so certificates normally agree with it exactly.

use crate::arith::*;
use crate::order::{Ctx, ExactOrder, OrderType};
use crate::quiver::*;
use crate::rho::Rho;
use crate::walk::{mutation_path, st_ok, walk, CVecCert, Descent, DescentKind};
use crate::{now_secs, py_tuple, uniform_caps, Certificate, DecideResult};
use num_traits::{Signed, Zero};
use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap, HashSet};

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

/// test knob (native only): MA_AUTO_SKIP=vortex,sub3,comb skips the named early filters, so that tests reach the
/// scheduler, the c-vector certificates and the late filters (tests/run_py_auto.py monkeypatches the same steps)
fn skip(name: &str) -> bool {
    thread_local! {
        static SKIP: String = std::env::var("MA_AUTO_SKIP").unwrap_or_default();
    }
    SKIP.with(|s| s.split(',').any(|x| x == name))
}

/// test knob (native only): MA_AUTO_LATE=N runs the late filters after N instead of 4000 descent steps
fn late_filters_after() -> u64 {
    thread_local! {
        static LATE: u64 = std::env::var("MA_AUTO_LATE").ok().and_then(|v| v.parse().ok()).unwrap_or(4000);
    }
    LATE.with(|l| *l)
}

const CHUNK: u64 = 32;
const STAT_NAMES: [&str; 8] = ["classes", "unit", "none", "wild", "G_empty", "tasks", "rejected_orders", "steps"];

/// progress callback for auto: (finished or dropped tasks, total tasks)
pub type AutoProgress<'a> = Option<&'a mut dyn FnMut(usize, usize)>;

/// `_decide_auto` of the reference for a connected, non-acyclic quiver B
pub fn decide_auto(b: &Mat, ctx: &mut Ctx, mut progress: AutoProgress) -> DecideResult {
    let t0 = now_secs();
    let n = b.len();
    let beta = max_abs_entry(b);
    let mut st = [0u64; 8];
    let done = |ans: &'static str, why: String, cert: Option<Certificate>, st: &[u64; 8]| DecideResult {
        answer: ans,
        reason: why,
        certificate: cert,
        components: None,
        stats: STAT_NAMES.iter().zip(st.iter()).map(|(k, v)| (*k, *v)).collect(),
        seconds: now_secs() - t0,
        verified: None,
    };
    let fmt_list = |v: &[usize]| crate::fmt_list(v);
    if let Some(v) = if skip("vortex") { None } else { vortex_filter(b) } {
        let why = format!("the in- or out-neighbourhood of vertex {} has an oriented cycle ([Ne, Thm 4.4])", v);
        return done("NO", why, None, &st);
    }
    if let Some((s, how)) = if skip("sub3") { None } else { subquiver_filter(b, 3, ctx) } {
        let why = format!("full subquiver on {} is not mutation-acyclic ({}; [BMR])", fmt_list(&s), how);
        return done("NO", why, None, &st);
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
        return done("YES", why, Some(Certificate::MutationPath { path, acyclic }), &st);
    }
    let cls = {
        let _t = crate::prof::timer("lambda_classes");
        lambda_classes(b)
    };
    st[0] = cls.len() as u64;
    if cls.is_empty() {
        return done("NO", "Lambda(B) is empty: no totally proper cyclic ordering (Theorem P, [Ne])".into(), None, &st);
    }
    let (n_cap, e_cap) = uniform_caps(n, &beta);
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
                st[1] += 1;
                unit = true;
                continue;
            }
            OrderType::None => {
                st[2] += 1;
                continue;
            }
            OrderType::Wild => st[3] += 1,
        }
        if !g_set_nonempty(&od) {
            st[4] += 1; // never certifies (Theorem W(a))
            continue;
        }
        let grid = {
            let _t = crate::prof::timer("grid");
            od.grid(ctx)
        };
        for s in grid {
            tasks.push(Task { cls: ci, od: ods.len(), descent: Descent::new(&s, &n_cap, &e_cap), s });
            st[5] += 1;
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
                    st[7] += CHUNK;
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
                    return done("YES", why, Some(Certificate::CVectors(cert)), &st);
                }
                Some(TaskEnd::Bad(why)) => {
                    bad[t.cls] += 1;
                    if bad[t.cls] == n + 1 {
                        st[6] += 1;
                    }
                    if why == "stuck" || why == "zero" {
                        // one-class NO rule (write-up Corollary cor:R2)
                        stuckzero[t.cls] += 1;
                        if stuckzero[t.cls] == n + 1 {
                            let why = format!(
                                "n+1 values of s end stuck or at a zero height at order {} (Corollary R2)",
                                py_tuple(&ods[t.od].order)
                            );
                            return done("NO", why, None, &st);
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
        if !tasks.is_empty() && !late_done && st[7] >= late_filters_after() {
            late_done = true;
            if n >= 5 {
                let _t = crate::prof::timer("subquiver4");
                if let Some((s, how)) = subquiver_filter(b, 4, ctx) {
                    let why = format!("full subquiver on {} is not mutation-acyclic ({}; [BMR])", fmt_list(&s), how);
                    return done("NO", why, None, &st);
                }
            }
            if n <= 5 {
                let _t = crate::prof::timer("coxeter_candidates");
                let f = ExactOrder::new(b, &cls[0], ctx).f;
                if let Some(c) = coxeter_candidates(&f, 300000) {
                    if c.is_empty() {
                        let why = "no connected acyclic quiver has the Coxeter polynomial of Lambda(B) (Lemma candidate)";
                        return done("NO", why.into(), None, &st);
                    }
                }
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
            return done("YES", why, Some(Certificate::MutationPath { path, acyclic }), &st);
        }
    }
    done("NO", "no class of Lambda(B) gives a certificate (Theorem D, Corollary 7.4)".into(), None, &st)
}
