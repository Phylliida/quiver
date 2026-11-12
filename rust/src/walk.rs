//! Height descent, axis walk, certificate search, and the mutation path recovered from a certificate.

use crate::arith::*;
use crate::order::ExactOrder;
use crate::quiver::*;
use num_traits::{One, Signed, Zero};
use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap};

/// Speyer-Thomas conditions in companion form: same sign a<b: U_ab <= 0; negative before positive: U_ab = 0
pub fn st_ok(u: &Mat, eps: &[i32]) -> bool {
    let n = u.len();
    if eps.iter().any(|&e| e == 0) {
        return false;
    }
    for a in 0..n {
        for b in a + 1..n {
            if eps[a] == eps[b] && is_pos(&u[a][b]) {
                return false;
            }
            if eps[a] == -1 && eps[b] == 1 && !u[a][b].is_zero() {
                return false;
            }
        }
    }
    true
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DescentKind {
    Obtuse,
    Stuck,
    Zero,
    Cap,
}

fn use_slow_descent() -> bool {
    thread_local! {
        static SLOW: bool = std::env::var("MA_SLOW_DESCENT").map(|v| v == "1").unwrap_or(false);
    }
    SLOW.with(|s| *s)
}

/// exact greedy height descent towards s lam_+ + lam_-/s -> (kind, Gamma rows)
pub fn descent(od: &mut ExactOrder, s: &Q, n_cap: &Z, e_cap: &Z) -> (DescentKind, Mat) {
    if use_slow_descent() {
        descent_ref(od, s, n_cap, e_cap)
    } else {
        descent_fast(od, s, n_cap, e_cap)
    }
}

/// the same descent with every sign through the fast engine (fast.rs); identical results and levels
pub fn descent_fast(od: &mut ExactOrder, s: &Q, n_cap: &Z, e_cap: &Z) -> (DescentKind, Mat) {
    use crate::fast::{Engine, Iv, Terms, T};
    let n = od.n;
    let sm = sym(&od.u);
    let a2 = &s.n * &s.n;
    let b2 = &s.d * &s.d;
    let phi: Vec<Poly> = {
        let r = od.r.as_ref().unwrap();
        (0..n).map(|k| r.reduce(&padd(&pscale(&od.lp[k], &a2), &pscale(&od.lm[k], &b2)))).collect()
    };
    let r = od.r.as_mut().unwrap();
    let mut g = identity(n);
    let mut hs = phi;
    let mut sg = vec![1i64; n];
    for i in 0..n {
        let si = r.sign_reduced(&hs[i]);
        if si == 0 {
            return (DescentKind::Zero, g);
        }
        if si < 0 {
            g[i] = pneg(&g[i]);
            hs[i] = pneg(&hs[i]);
            sg[i] = -1;
        }
    }
    let mut gs: Mat = (0..n).map(|i| (0..n).map(|j| &sm[i][j] * (sg[i] * sg[j])).collect()).collect();
    let n_cap_u64: Option<u64> = if n_cap.bits() < 63 { Some(u64::try_from(n_cap).unwrap()) } else { None };
    let e_cap_bits = e_cap.bits();
    let mut steps: u64 = 0;
    let two = z(2);
    // short descents (the common case) use the reference sign directly; the engine (with its setup cost) takes over
    // after ENGINE_AFTER steps. Both give identical signs and levels.
    const ENGINE_AFTER: u64 = 48;
    let mut eng: Option<Engine> = None;
    let mut sign = |eng: &mut Option<Engine>, r: &mut crate::rho::Rho, t: &Terms, hs: &[Poly]| -> i32 {
        match eng {
            Some(e) => e.sign(r, t, hs),
            None => r.sign_reduced(&crate::fast::exact_poly(t, hs)),
        }
    };
    loop {
        if let Some(nc) = n_cap_u64 {
            if steps >= nc {
                break;
            }
        }
        // candidates (i, j, al, enclosure of al, key is x = al H_j (true) or y = 2 H_i - al H_j (false))
        let mut cands: Vec<(usize, usize, Z, Iv, bool)> = vec![];
        for i in 0..n {
            for j in 0..n {
                if i == j || !is_pos(&gs[i][j]) {
                    continue;
                }
                let al = &gs[i][j];
                let alf = Iv::from_z(al);
                // y = 2 H_i - al H_j > 0 ?
                let ty = [T::int(2, i), T::big(-1, al, alf, j)];
                if sign(&mut eng, r, &ty, &hs) > 0 {
                    // y - x = 2 H_i - 2 al H_j >= 0 ?  key = x = al H_j, else key = y
                    let tyx = [T::int(2, i), T::big(-2, al, alf, j)];
                    let kx = sign(&mut eng, r, &tyx, &hs) >= 0;
                    cands.push((i, j, al.clone(), alf, kx));
                }
            }
        }
        if cands.is_empty() {
            let acute = (0..n).any(|i| (i + 1..n).any(|j| is_pos(&gs[i][j])));
            return (if acute { DescentKind::Stuck } else { DescentKind::Obtuse }, g);
        }
        fn key_terms<'a>(c: &'a (usize, usize, Z, Iv, bool), out: &mut Vec<T<'a>>, neg: bool) {
            let sg = if neg { -1 } else { 1 };
            if c.4 {
                out.push(T { c: sg, z: Some(&c.2), zf: c.3, i: c.1 });
            } else {
                out.push(T::int(2 * sg, c.0));
                out.push(T { c: -sg, z: Some(&c.2), zf: c.3, i: c.1 });
            }
        }
        let mut bi = 0;
        let mut tbuf: Vec<T<'_>> = Vec::with_capacity(4);
        for ci in 1..cands.len() {
            tbuf.clear();
            key_terms(&cands[ci], &mut tbuf, false);
            key_terms(&cands[bi], &mut tbuf, true);
            if sign(&mut eng, r, &tbuf, &hs) > 0 {
                bi = ci;
            }
        }
        drop(tbuf);
        let (i, j, al, alf, _) = cands.swap_remove(bi);
        let _tstep = crate::prof::timer("step_exact");
        let mut v: Vec<Z> = (0..n).map(|k| &g[i][k] - &al * &g[j][k]).collect();
        let mut hv = psub(&hs[i], &pscale(&hs[j], &al));
        drop(_tstep);
        let sv = sign(&mut eng, r, &[T::int(1, i), T::big(-1, &al, alf, j)], &hs);
        if sv == 0 {
            return (DescentKind::Zero, g);
        }
        let mut e = 1i64;
        if sv < 0 {
            v = pneg(&v);
            hv = pneg(&hv);
            e = -1;
        }
        let vbits = max_abs_bits(&v);
        let over = vbits > e_cap_bits || (vbits == e_cap_bits && abs_max(&v) > *e_cap);
        g[i] = v;
        hs[i] = hv;
        if let Some(en) = eng.as_mut() {
            en.update(r, &hs, i, j, &al, e);
        }
        for k in 0..n {
            if k != i {
                let nv = &gs[i][k] - &al * &gs[j][k];
                let nv = if e < 0 { -nv } else { nv };
                gs[k][i] = nv.clone();
                gs[i][k] = nv;
            }
        }
        steps += 1;
        if eng.is_none() && steps >= ENGINE_AFTER {
            eng = Some(Engine::new(r, &hs));
        }
        if steps % 20000 == 0 && std::env::var("MA_TRACE").is_ok() {
            let gb = g.iter().map(|r| max_abs_bits(r)).max().unwrap();
            let hb = hs.iter().map(|p| max_abs_bits(p)).max().unwrap();
            eprintln!("fast descent step {} k {} Gbits {} Hbits {} signs {} eng {:?} al {}", steps, r.k, gb, hb, r.stats.sign_calls, eng.as_ref().map(|e| e.stats), al.bits());
        }
        if over {
            return (DescentKind::Cap, g);
        }
    }
    (DescentKind::Cap, g)
}

/// the reference descent (every sign through Rho::sign_reduced)
pub fn descent_ref(od: &mut ExactOrder, s: &Q, n_cap: &Z, e_cap: &Z) -> (DescentKind, Mat) {
    let n = od.n;
    let sm = sym(&od.u);
    let a2 = &s.n * &s.n;
    let b2 = &s.d * &s.d;
    let phi: Vec<Poly> = {
        let r = od.r.as_ref().unwrap();
        (0..n).map(|k| r.reduce(&padd(&pscale(&od.lp[k], &a2), &pscale(&od.lm[k], &b2)))).collect()
    };
    let r = od.r.as_mut().unwrap();
    let mut g = identity(n);
    let mut hs = phi;
    let mut sg = vec![1i64; n];
    for i in 0..n {
        let si = r.sign_reduced(&hs[i]);
        if si == 0 {
            return (DescentKind::Zero, g);
        }
        if si < 0 {
            g[i] = pneg(&g[i]);
            hs[i] = pneg(&hs[i]);
            sg[i] = -1;
        }
    }
    let mut gs: Mat = (0..n).map(|i| (0..n).map(|j| &sm[i][j] * (sg[i] * sg[j])).collect()).collect();
    // caps are astronomically large; compare by bit length first
    let n_cap_u64: Option<u64> = if n_cap.bits() < 63 { Some(u64::try_from(n_cap).unwrap()) } else { None };
    let e_cap_bits = e_cap.bits();
    let mut steps: u64 = 0;
    let two = z(2);
    loop {
        if let Some(nc) = n_cap_u64 {
            if steps >= nc {
                break;
            }
        }
        // candidates (i, j, al, key): all candidate tests first, then the comparisons (same order of sign calls as
        // the reference; the order matters for the level reached only when some value is exactly zero)
        let mut cands: Vec<(usize, usize, Z, Poly)> = vec![];
        for i in 0..n {
            for j in 0..n {
                if i == j || !is_pos(&gs[i][j]) {
                    continue;
                }
                let al = gs[i][j].clone();
                let x = pscale(&hs[j], &al);
                let y = psub(&pscale(&hs[i], &two), &x);
                if r.sign_reduced(&y) > 0 {
                    let key = if r.sign_reduced(&psub(&y, &x)) >= 0 { x } else { y };
                    cands.push((i, j, al, key));
                }
            }
        }
        if cands.is_empty() {
            let acute = (0..n).any(|i| (i + 1..n).any(|j| is_pos(&gs[i][j])));
            return (if acute { DescentKind::Stuck } else { DescentKind::Obtuse }, g);
        }
        let mut bi = 0;
        for ci in 1..cands.len() {
            if r.sign_reduced(&psub(&cands[ci].3, &cands[bi].3)) > 0 {
                bi = ci;
            }
        }
        let best = Some(cands.swap_remove(bi));
        let (i, j, al, _) = best.unwrap();
        let mut v: Vec<Z> = (0..n).map(|k| &g[i][k] - &al * &g[j][k]).collect();
        let mut hv = psub(&hs[i], &pscale(&hs[j], &al));
        let sv = r.sign_reduced(&hv);
        if sv == 0 {
            return (DescentKind::Zero, g);
        }
        let mut e = 1i64;
        if sv < 0 {
            v = pneg(&v);
            hv = pneg(&hv);
            e = -1;
        }
        let vbits = max_abs_bits(&v);
        let over = vbits > e_cap_bits || (vbits == e_cap_bits && abs_max(&v) > *e_cap);
        g[i] = v;
        hs[i] = hv;
        for k in 0..n {
            if k != i {
                let nv = &gs[i][k] - &al * &gs[j][k];
                let nv = if e < 0 { -nv } else { nv };
                gs[k][i] = nv.clone();
                gs[i][k] = nv;
            }
        }
        steps += 1;
        if steps >= 20000 && steps < 20040 && std::env::var("MA_TRACE2").is_ok() {
            // diagnostics only (floating point never enters a decision)
            let hv: Vec<String> = (0..n).map(|q| { let (lo, _) = r.bounds(&hs[q]); let x = lo.n.bits() as i64 - lo.d.bits() as i64; format!("{}", x) }).collect();
            eprintln!("step {} i {} j {} al {} e {} log2h {:?} gs {:?}", steps, i, j, al, e, hv, gs.iter().map(|row| row.iter().map(|x| x.bits()).collect::<Vec<_>>()).collect::<Vec<_>>());
        }
        if steps % 2000 == 0 && std::env::var("MA_TRACE").is_ok() {
            let gb = g.iter().map(|r| max_abs_bits(r)).max().unwrap();
            let hb = hs.iter().map(|p| max_abs_bits(p)).max().unwrap();
            eprintln!("descent step {} k {} Gbits {} Hbits {} signs {} snaphits {}", steps, r.k, gb, hb, r.stats.sign_calls, r.stats.snap_hits);
        }
        if over {
            return (DescentKind::Cap, g);
        }
    }
    (DescentKind::Cap, g)
}

pub fn gram(u: &Mat, g: &Mat) -> Mat {
    mat_mul(&mat_mul(g, u), &transpose(g))
}

pub fn tri_order(gm: &Mat) -> Option<Vec<usize>> {
    let n = gm.len();
    if (0..n).any(|i| !gm[i][i].is_one()) {
        return None;
    }
    let mut rem: Vec<bool> = vec![true; n];
    let mut order = vec![];
    for _ in 0..n {
        let cand = (0..n).find(|&v| rem[v] && (0..n).all(|x| !rem[x] || x == v || gm[x][v].is_zero()));
        match cand {
            None => return None,
            Some(v) => {
                order.push(v);
                rem[v] = false;
            }
        }
    }
    Some(order)
}

pub fn acyclic_from_gamma(u: &Mat, g: &Mat) -> Option<(Mat, Vec<usize>)> {
    let n = u.len();
    let gm = gram(u, g);
    let pi = tri_order(&gm)?;
    let mut b0 = zeros(n, n);
    for x in 0..n {
        for y in x + 1..n {
            let w = -&gm[pi[x]][pi[y]];
            if is_neg(&w) {
                return None;
            }
            b0[y][x] = -&w;
            b0[x][y] = w;
        }
    }
    Some((b0, pi))
}

pub fn reflect_basis(u: &Mat, g: &Mat, i: usize) -> Mat {
    let n = u.len();
    let s = sym(u);
    let gi = &g[i];
    let sgi: Vec<Z> = (0..n).map(|b| (0..n).map(|a| &gi[a] * &s[a][b]).sum()).collect();
    g.iter()
        .enumerate()
        .map(|(j, gj)| {
            if j == i {
                pneg(gi)
            } else {
                let p: Z = (0..n).map(|b| &sgi[b] * &gj[b]).sum();
                (0..n).map(|k| &gj[k] - &p * &gi[k]).collect()
            }
        })
        .collect()
}

/// search m in [-m_minus, m_plus] with C_m = (Gamma-coordinates of c^m e_k)_k sign-coherent and satisfying st_ok
/// (up to a global sign) -> (m, C, eps)
pub fn certify(od: &mut ExactOrder, gi: &Mat, win: (usize, usize)) -> Option<(i64, Mat, Vec<i32>)> {
    let _t = crate::prof::timer("certify");
    let (mp, mm) = win;
    let mut ms: Vec<i64> = vec![0];
    for m in 1..=mp.max(mm) {
        if m <= mp {
            ms.push(m as i64);
        }
        if m <= mm {
            ms.push(-(m as i64));
        }
    }
    let n = od.n;
    // machine-word copy of Gi when it fits (checked: |entries| < 2^62, so n <= 6 products sum below 2^127)
    let small = |m: &Mat| -> Option<Vec<i64>> {
        let mut v = Vec::with_capacity(n * n);
        for r in m {
            for x in r {
                if x.bits() > 62 {
                    return None;
                }
                v.push(i64::try_from(x).unwrap());
            }
        }
        Some(v)
    };
    let gis = if n <= 6 { small(gi) } else { None };
    for m in ms {
        let pm = od.power(m);
        // row r of C = (column r of c^m)^T Gi ; stop at the first row that is not sign-coherent
        let mut eps: Vec<i32> = Vec::with_capacity(n);
        let mut ok = true;
        let pms = match &gis {
            Some(_) => small(pm),
            None => None,
        };
        if let (Some(g), Some(p)) = (&gis, &pms) {
            for r in 0..n {
                let (mut pos, mut neg) = (false, false);
                for j in 0..n {
                    let mut acc: i128 = 0;
                    for k in 0..n {
                        acc += p[k * n + r] as i128 * g[k * n + j] as i128;
                    }
                    if acc > 0 {
                        pos = true;
                    } else if acc < 0 {
                        neg = true;
                    }
                }
                if pos && !neg {
                    eps.push(1);
                } else if neg && !pos {
                    eps.push(-1);
                } else {
                    ok = false;
                    break;
                }
            }
        } else {
            for r in 0..n {
                let mut row = vec![Z::zero(); n];
                for k in 0..n {
                    let x = &pm[k][r];
                    if x.is_zero() {
                        continue;
                    }
                    for j in 0..n {
                        if !gi[k][j].is_zero() {
                            row[j] += x * &gi[k][j];
                        }
                    }
                }
                let anynz = row.iter().any(|x| !x.is_zero());
                if anynz && row.iter().all(|x| !is_neg(x)) {
                    eps.push(1);
                } else if anynz && row.iter().all(|x| !is_pos(x)) {
                    eps.push(-1);
                } else {
                    ok = false;
                    break;
                }
            }
        }
        if !ok {
            continue;
        }
        let st = st_ok(&od.u, &eps);
        let neg: Vec<i32> = eps.iter().map(|x| -x).collect();
        let st_neg = !st && st_ok(&od.u, &neg);
        if st || st_neg {
            // the certificate matrix C = (c^m)^T Gi, exactly
            let pm = od.power(m).clone();
            let c = mat_mul(&transpose(&pm), gi);
            return if st { Some((m, c, eps)) } else { Some((m, neg_mat(&c), neg)) };
        }
    }
    None
}

#[derive(Clone, Debug)]
pub struct CVecCert {
    pub order: Vec<usize>,
    pub acyclic: Mat,
    pub c_vectors: Mat,
    pub m: i64,
    pub signs: Vec<i32>,
    pub gamma: Mat,
    pub pi: Vec<usize>,
    pub s: String,
    pub path: Vec<usize>,
    pub path_end: Mat,
}

/// axis walk through one period, starting from the chamber of the descent; certificate test in every chamber
pub fn walk(od: &mut ExactOrder, g0: &Mat, s: &Q) -> Option<CVecCert> {
    let n = od.n;
    let a2 = &s.n * &s.n;
    let b2 = &s.d * &s.d;
    let mut g = g0.clone();
    for _ in 0..n + 1 {
        let (b0, pi) = acyclic_from_gamma(&od.u, &g)?;
        if !is_connected(&b0) {
            return None;
        }
        let gi = {
            let _t = crate::prof::timer("int_inverse");
            int_inverse(&g)?
        };
        let win = od.window(&gi)?;
        if let Some((m, c, eps)) = certify(od, &gi, win) {
            let v: Mat = (0..n).map(|k| (0..n).map(|x| c[k][pi[x]].clone()).collect()).collect();
            return Some(CVecCert {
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
            });
        }
        let av: Vec<Poly> = g.iter().map(|gr| lin(gr, &od.lp)).collect();
        let bv: Vec<Poly> = g.iter().map(|gr| lin(gr, &od.lm)).collect();
        let r = od.r.as_mut().unwrap();
        let mut best: Option<usize> = None;
        for i in 0..n {
            if r.sign(&av[i]) < 0 {
                // theta_i < theta_best  <=>  B_best A_i - B_i A_best < 0
                match best {
                    None => best = Some(i),
                    Some(bi) => {
                        if r.sign(&psub(&pmul(&bv[bi], &av[i]), &pmul(&bv[i], &av[bi]))) < 0 {
                            best = Some(i);
                        }
                    }
                }
            }
        }
        let best = best?;
        // end of the period: theta_best >= rho^2 s^2  <=>  b^2 B_best + a^2 rho^2 A_best >= 0
        let mut shifted = vec![Z::zero(), Z::zero()];
        shifted.extend(av[best].iter().cloned());
        if r.sign(&padd(&pscale(&bv[best], &b2), &pscale(&shifted, &a2))) >= 0 {
            return None;
        }
        g = reflect_basis(&od.u, &g, best);
    }
    None
}

/// mutation at k of the extended exchange matrix [B; C] (principal coefficients; C has the c-vectors as columns)
pub fn extended_mutate(b: &Mat, c: &Mat, k: usize) -> (Mat, Mat) {
    let n = b.len();
    let mut c2 = zeros(n, n);
    for i in 0..n {
        for j in 0..n {
            if j == k {
                c2[i][j] = -&c[i][j];
            } else {
                let a = &c[i][k];
                let bb = &b[k][j];
                c2[i][j] = if is_pos(a) && is_pos(bb) {
                    &c[i][j] + a * bb
                } else if is_neg(a) && is_neg(bb) {
                    &c[i][j] - a * bb
                } else {
                    c[i][j].clone()
                };
            }
        }
    }
    (mutate(b, k), c2)
}

fn mat_norm1(y: &Mat) -> Z {
    let mut s = Z::zero();
    for r in y {
        for x in r {
            s += x.abs();
        }
    }
    s
}

/// a mutation sequence taking B to an acyclic quiver, recovered from a c-vector certificate (best-first search on
/// sum |C_ij| through genuine seeds; same tie-breaking as the reference's heap on (norm, depth, counter))
pub fn mutation_path(b: &Mat, order: &[usize], v: &Mat) -> Result<(Vec<usize>, Mat), String> {
    let n = b.len();
    let mut c = zeros(n, n);
    for a in 0..n {
        for i in 0..n {
            c[i][order[a]] = v[a][i].clone();
        }
    }
    // nodes: (B, C, parent, last move)
    struct Node {
        b: Mat,
        c: Mat,
        parent: usize,
        mv: usize,
    }
    let mut nodes: Vec<Node> = vec![];
    let mut seen: HashMap<(Mat, Mat), ()> = HashMap::new();
    let mut heap: BinaryHeap<Reverse<(Z, usize, usize)>> = BinaryHeap::new(); // (norm, depth, counter=node index)
    seen.insert((b.clone(), c.clone()), ());
    heap.push(Reverse((mat_norm1(&c), 0, 0)));
    nodes.push(Node { b: b.clone(), c, parent: usize::MAX, mv: usize::MAX });
    while let Some(Reverse((_f, d, idx))) = heap.pop() {
        if is_acyclic(&nodes[idx].b) {
            let mut path = vec![];
            let mut x = idx;
            while nodes[x].parent != usize::MAX {
                path.push(nodes[x].mv);
                x = nodes[x].parent;
            }
            path.reverse();
            return Ok((path, nodes[idx].b.clone()));
        }
        for k in 0..n {
            let (b2, c2) = extended_mutate(&nodes[idx].b, &nodes[idx].c, k);
            let key = (b2, c2);
            if seen.contains_key(&key) {
                continue;
            }
            let (b2, c2) = key;
            seen.insert((b2.clone(), c2.clone()), ());
            let cnt = nodes.len();
            heap.push(Reverse((mat_norm1(&c2), d + 1, cnt)));
            nodes.push(Node { b: b2, c: c2, parent: idx, mv: k });
        }
    }
    Err("no acyclic quiver reached; the certificate is not valid".into())
}

