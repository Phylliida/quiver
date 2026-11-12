//! Decide whether a quiver is mutation-acyclic: exact arithmetic, guaranteed termination.
//!
//! A port of `quiver-mutation/mutation_acyclic.py` (the bounded axis walk of the write-up, Section 6: Algorithm 4'
//! and Remark rem:exactimpl). Every number in the decision logic is a big integer or a rational built from big
//! integers; there is no floating point. Real algebraic numbers rho are integer polynomials with a dyadic isolating
//! interval; signs are decided by interval evaluation with an exact zero test (gcd with the defining polynomial).
//! The sequence of refinements of every isolating interval is the same as in the Python reference, so the answers,
//! certificates and mutation paths are identical.
//!
//! * YES answers carry a certificate that `verify::verify_certificate` re-checks independently: c-vectors satisfying
//!   the Speyer-Thomas conditions (arXiv:1203.0277, Thms 1.4 and 7.2), or an explicit mutation sequence in finite
//!   type. Every YES also carries an explicit mutation sequence from the input to an acyclic quiver.
//! * NO answers rest on Theorem D of the write-up.

#[cfg(any(all(target_os = "linux", target_env = "musl"), target_arch = "wasm32"))]
mod alloc_cache;
#[cfg(any(all(target_os = "linux", target_env = "musl"), target_arch = "wasm32"))]
#[global_allocator]
static ALLOC: alloc_cache::Cache = alloc_cache::Cache;

pub mod arith;
pub mod auto;
pub mod fast;
pub mod json;
pub mod order;
pub mod prof;
pub mod quiver;
pub mod rho;
pub mod verify;
pub mod walk;
#[cfg(target_arch = "wasm32")]
pub mod wasm;

use arith::*;
use json::J;
use num_traits::{One, Signed};
use order::{Ctx, ExactOrder, OrderType};
use quiver::*;
use std::collections::{HashSet, VecDeque};
use walk::{descent, mutation_path, walk, CVecCert, DescentKind};

// =====================================================================================================================
// time (display only)
// =====================================================================================================================

#[cfg(not(target_arch = "wasm32"))]
pub fn now_secs() -> f64 {
    use std::sync::OnceLock;
    use std::time::Instant;
    static T0: OnceLock<Instant> = OnceLock::new();
    T0.get_or_init(Instant::now).elapsed().as_secs_f64()
}

#[cfg(target_arch = "wasm32")]
pub fn now_secs() -> f64 {
    js_sys::Date::now() / 1000.0
}

// =====================================================================================================================
// results
// =====================================================================================================================

#[derive(Clone, Debug)]
pub enum Certificate {
    AcyclicInput { acyclic: Mat },
    MutationPath { path: Vec<usize>, acyclic: Mat },
    CVectors(CVecCert),
}

impl Certificate {
    pub fn kind(&self) -> &'static str {
        match self {
            Certificate::AcyclicInput { .. } => "acyclic-input",
            Certificate::MutationPath { .. } => "mutation-path",
            Certificate::CVectors(_) => "c-vectors",
        }
    }
    /// the acyclic quiver of the certificate
    pub fn acyclic(&self) -> &Mat {
        match self {
            Certificate::AcyclicInput { acyclic } => acyclic,
            Certificate::MutationPath { acyclic, .. } => acyclic,
            Certificate::CVectors(c) => &c.acyclic,
        }
    }
    /// (mutation path from the input, acyclic quiver it reaches)
    pub fn path_and_end(&self) -> (Vec<usize>, &Mat) {
        match self {
            Certificate::AcyclicInput { acyclic } => (vec![], acyclic),
            Certificate::MutationPath { path, acyclic } => (path.clone(), acyclic),
            Certificate::CVectors(c) => (c.path.clone(), &c.path_end),
        }
    }

    pub fn to_json(&self, plain: bool) -> J {
        match self {
            Certificate::AcyclicInput { acyclic } => {
                J::obj(vec![("kind", J::s("acyclic-input")), ("acyclic", J::zmat(acyclic, plain))])
            }
            Certificate::MutationPath { path, acyclic } => J::obj(vec![
                ("kind", J::s("mutation-path")),
                ("path", J::uvec(path)),
                ("acyclic", J::zmat(acyclic, plain)),
            ]),
            Certificate::CVectors(c) => J::obj(vec![
                ("kind", J::s("c-vectors")),
                ("order", J::uvec(&c.order)),
                ("acyclic", J::zmat(&c.acyclic, plain)),
                ("c_vectors", J::zmat(&c.c_vectors, plain)),
                ("m", J::i(c.m)),
                ("signs", J::Arr(c.signs.iter().map(|&x| J::i(x as i64)).collect())),
                ("gamma", J::zmat(&c.gamma, plain)),
                ("pi", J::uvec(&c.pi)),
                ("s", J::s(&c.s)),
                ("path", J::uvec(&c.path)),
                ("path_end", J::zmat(&c.path_end, plain)),
            ]),
        }
    }
}

#[derive(Clone, Debug)]
pub struct DecideResult {
    pub answer: &'static str,
    pub reason: String,
    pub certificate: Option<Certificate>,
    pub components: Option<Vec<(Vec<usize>, DecideResult)>>,
    pub stats: Vec<(&'static str, u64)>,
    pub seconds: f64,
    pub verified: Option<String>,
}

impl DecideResult {
    pub fn yes(&self) -> bool {
        self.answer == "YES"
    }

    /// Python's Result.to_dict (plain = false: big integers as JSON numbers) or the page's toPlain(result)
    /// (plain = true: big integers as decimal strings, components as [vertices, result] pairs, plus `verified`).
    pub fn to_json(&self, plain: bool) -> J {
        let mut v: Vec<(&str, J)> = vec![
            ("answer", J::s(self.answer)),
            ("reason", J::s(&self.reason)),
            ("seconds", J::f(self.seconds)),
            ("stats", J::Obj(self.stats.iter().map(|(k, x)| (k.to_string(), J::Num(x.to_string()))).collect())),
        ];
        if let Some(c) = &self.certificate {
            v.push(("certificate", c.to_json(plain)));
        }
        if let Some(cs) = &self.components {
            v.push((
                "components",
                J::Arr(
                    cs.iter()
                        .map(|(vs, r)| {
                            if plain {
                                J::Arr(vec![J::uvec(vs), r.to_json(plain)])
                            } else {
                                J::obj(vec![("vertices", J::uvec(vs)), ("result", r.to_json(plain))])
                            }
                        })
                        .collect(),
                ),
            ));
        }
        if plain {
            if let Some(m) = &self.verified {
                v.push(("verified", J::s(m)));
            }
        }
        J::obj(v)
    }

    /// per component: vertices, answer, reason, kind, the mutation path (component-local indices) and the acyclic
    /// quiver it reaches (the page's MutationAcyclic.pathsOf)
    pub fn paths_json(&self, n: usize, plain: bool) -> J {
        let parts: Vec<(Vec<usize>, &DecideResult)> = match &self.components {
            Some(cs) => cs.iter().map(|(v, r)| (v.clone(), r)).collect(),
            None => vec![((0..n).collect(), self)],
        };
        J::Arr(
            parts
                .iter()
                .map(|(comp, r)| {
                    let (kind, path, end) = match &r.certificate {
                        Some(c) => {
                            let (p, e) = c.path_and_end();
                            (J::s(c.kind()), J::uvec(&p), J::zmat(e, plain))
                        }
                        None => (J::Null, J::Null, J::Null),
                    };
                    J::obj(vec![
                        ("vertices", J::uvec(comp)),
                        ("answer", J::s(r.answer)),
                        ("reason", J::s(&r.reason)),
                        ("kind", kind),
                        ("path", path),
                        ("end", end),
                    ])
                })
                .collect(),
        )
    }
}

// =====================================================================================================================
// finite type, caps, main entry points
// =====================================================================================================================


/// canonical form of a quiver under relabelling (same algorithm and output as the reference's canonical_form):
/// colour refinement by (colour, sorted multiset of (neighbour colour, arrow weight)), then individualization of the
/// first non-singleton cell, minimised over the branches. Returns the upper triangle of the canonically ordered matrix.
pub fn canon_upper(m: &[i64], n: usize) -> Vec<i64> {
    fn refine(m: &[i64], n: usize, mut col: Vec<usize>) -> Vec<usize> {
        loop {
            let sig: Vec<(usize, Vec<(usize, i64)>)> = (0..n)
                .map(|v| {
                    let mut nb: Vec<(usize, i64)> =
                        (0..n).filter(|&w| m[v * n + w] != 0).map(|w| (col[w], m[v * n + w])).collect();
                    nb.sort();
                    (col[v], nb)
                })
                .collect();
            let mut uniq = sig.clone();
            uniq.sort();
            uniq.dedup();
            let new: Vec<usize> = sig.iter().map(|x| uniq.binary_search(x).unwrap()).collect();
            let distinct = |c: &Vec<usize>| {
                let mut u = c.clone();
                u.sort();
                u.dedup();
                u.len()
            };
            if distinct(&new) == distinct(&col) {
                return new;
            }
            col = new;
        }
    }
    fn search(m: &[i64], n: usize, col: Vec<usize>, best: &mut Option<Vec<i64>>) {
        let col = refine(m, n, col);
        let mut sorted = col.clone();
        sorted.sort();
        sorted.dedup();
        if sorted.len() == n {
            let mut order: Vec<usize> = (0..n).collect();
            order.sort_by_key(|&v| col[v]);
            let t: Vec<i64> =
                (0..n).flat_map(|i| (i + 1..n).map(move |j| (i, j))).map(|(i, j)| m[order[i] * n + order[j]]).collect();
            if best.as_ref().map_or(true, |b| t < *b) {
                *best = Some(t);
            }
            return;
        }
        let c = *sorted.iter().find(|&&x| col.iter().filter(|&&y| y == x).count() > 1).unwrap();
        let cell: Vec<usize> = (0..n).filter(|&v| col[v] == c).collect();
        for &v in &cell {
            let nc: Vec<usize> =
                col.iter().enumerate().map(|(w, &x)| 2 * x + if x > c || (x == c && w != v) { 1 } else { 0 }).collect();
            search(m, n, nc, best);
        }
    }
    let mut best = None;
    search(m, n, vec![0; n], &mut best);
    best.unwrap_or_default()
}

/// breadth-first search over the quivers with all |b_ij| <= 2 that are mutation equivalent to B through such quivers
/// (a finite set) -> (path, acyclic quiver). Complete for finite mutation type (FST).
///
/// Same search as the reference (keys: canon_upper, i.e. up to isomorphism; same breadth-first order, so the same
/// path), with compact states: the upper triangle packed in base 5 into a u128 (n <= 11) and parent pointers instead
/// of stored paths.
pub fn finite_search(b: &Mat) -> Option<(Vec<usize>, Mat)> {
    let n = b.len();
    let two = z(2);
    if n > 11 || b.iter().flatten().any(|v| v.abs() > two) {
        return finite_search_big(b);
    }
    let pairs: Vec<(usize, usize)> = (0..n).flat_map(|i| (i + 1..n).map(move |j| (i, j))).collect();
    let pack = |m: &[i8]| -> u128 {
        let mut x: u128 = 0;
        for &(i, j) in pairs.iter().rev() {
            x = x * 5 + (m[i * n + j] + 2) as u128;
        }
        x
    };
    let unpack = |mut x: u128| -> Vec<i8> {
        let mut m = vec![0i8; n * n];
        for &(i, j) in pairs.iter() {
            let v = (x % 5) as i8 - 2;
            x /= 5;
            m[i * n + j] = v;
            m[j * n + i] = -v;
        }
        m
    };
    let key = |m: &[i8]| -> u128 {
        let mi: Vec<i64> = m.iter().map(|&v| v as i64).collect();
        let mut x: u128 = 0;
        for &v in canon_upper(&mi, n).iter().rev() {
            x = x * 5 + (v + 2) as u128;
        }
        x
    };
    let acyclic = |m: &[i8]| -> bool {
        let mut rem = vec![true; n];
        for _ in 0..n {
            match (0..n).find(|&v| rem[v] && (0..n).all(|w| !rem[w] || m[w * n + v] <= 0)) {
                None => return false,
                Some(v) => rem[v] = false,
            }
        }
        true
    };
    let m0: Vec<i8> = b.iter().flatten().map(|v| i8::try_from(v).unwrap()).collect();
    let mut seen: HashSet<u128> = HashSet::new();
    seen.insert(key(&m0));
    // breadth-first: nodes are appended in queue order; (packed quiver, parent, move)
    let mut nodes: Vec<(u128, u32, u8)> = vec![(pack(&m0), u32::MAX, 0)];
    let mut head = 0usize;
    let mut y = vec![0i8; n * n];
    while head < nodes.len() {
        let x = unpack(nodes[head].0);
        if acyclic(&x) {
            let mut path = vec![];
            let mut i = head;
            while nodes[i].1 != u32::MAX {
                path.push(nodes[i].2 as usize);
                i = nodes[i].1 as usize;
            }
            path.reverse();
            let bm: Mat = (0..n).map(|i| (0..n).map(|j| Z::from(x[i * n + j])).collect()).collect();
            return Some((path, bm));
        }
        for k in 0..n {
            // mutation at k; skip if some |entry| > 2
            let mut ok = true;
            for i in 0..n {
                for j in 0..n {
                    let v = if i == k || j == k {
                        -x[i * n + j]
                    } else {
                        let (a, c) = (x[i * n + k], x[k * n + j]);
                        x[i * n + j] + if a > 0 && c > 0 { a * c } else if a < 0 && c < 0 { -a * c } else { 0 }
                    };
                    if v.abs() > 2 {
                        ok = false;
                    }
                    y[i * n + j] = v;
                }
            }
            if !ok {
                continue;
            }
            if seen.insert(key(&y)) {
                assert!(nodes.len() < u32::MAX as usize, "finite_search: too many quivers");
                nodes.push((pack(&y), head as u32, k as u8));
            }
        }
        head += 1;
    }
    None
}

/// the reference's finite_search on big-integer matrices (inputs with an entry > 2, or n > 11)
fn finite_search_big(b: &Mat) -> Option<(Vec<usize>, Mat)> {
    let n = b.len();
    let key = |x: &Mat| -> Vec<i64> {
        let mi: Vec<i64> = x.iter().flatten().map(|v| i64::try_from(v).unwrap()).collect();
        canon_upper(&mi, n)
    };
    let two = z(2);
    let mut seen: HashSet<Vec<i64>> = HashSet::new();
    seen.insert(key(b));
    let mut dq: VecDeque<(Mat, Vec<usize>)> = VecDeque::new();
    dq.push_back((b.clone(), vec![]));
    while let Some((x, path)) = dq.pop_front() {
        if is_acyclic(&x) {
            return Some((path, x));
        }
        for k in 0..n {
            let y = mutate(&x, k);
            if y.iter().flatten().any(|v| v.abs() > two) {
                continue;
            }
            let ky = key(&y);
            if !seen.contains(&ky) {
                seen.insert(ky);
                let mut p2 = path.clone();
                p2.push(k);
                dq.push_back((y, p2));
            }
        }
    }
    None
}

/// integer upper bounds for N_* and E_* (write-up, Lemma 'Uniform caps')
pub fn uniform_caps(n: usize, beta: &Z) -> (Z, Z) {
    let nz = Z::from(n as u64);
    let pw = |x: &Z, e: usize| num_traits::pow(x.clone(), e);
    let a = Z::one() + beta;
    let lam = &nz * pw(&a, n);
    let x1 = factorial(n - 1) * pw(&(z(2) * &lam), n - 1);
    let aq = z(2) * (isqrt(&lam) + 1);
    let lamq = &nz * pw(&aq, n);
    let x2 = factorial(n - 1) * pw(&(z(2) * &lamq), n - 1);
    let x3 = &nz * &aq * &x2;
    let x4 = &nz * &nz * &aq * pw(&x2, 2);
    let inv_xi = pw(&(&nz * &nz * pw(&a, n - 1) * pw(&x1, 2)), n - 1);
    let inv_nu = pw(&x3, 2 * (n - 1)) * &x4;
    let inv_delta = z(2) * z(2 * n as i64 + 1) * pw(&(&lam + 1), n);
    let h = z(2) * &lam * &x1;
    let r = h * inv_delta * (isqrt(&(inv_xi * inv_nu)) + 1);
    (&nz * pw(&(Z::one() + &r), n), factorial(n) * pw(&r, n))
}

/// the uniform caps (N_*, E_*) of `uniform_caps`, computed exactly only when a comparison needs them: for n >= 15
/// they have millions of bits (computing them took most of the time of SELECT there), while the descents compare
/// against them only through rigorous lower bounds on log2 (from the same formulas with bit lengths) unless a value
/// comes close
pub struct Caps {
    n: usize,
    beta: Z,
    exact: std::cell::OnceCell<(Z, Z)>,
    /// integers with N_* >= 2^n_lg and E_* >= 2^e_lg
    pub n_lg: u64,
    pub e_lg: u64,
}

impl Caps {
    pub fn new(n: usize, beta: &Z) -> Caps {
        let (n_lg, e_lg) = caps_log2_lower(n, beta);
        Caps { n, beta: beta.clone(), exact: std::cell::OnceCell::new(), n_lg, e_lg }
    }
    /// (N_*, E_*) exactly
    pub fn exact(&self) -> &(Z, Z) {
        self.exact.get_or_init(|| {
            let _t = prof::timer("uniform_caps");
            uniform_caps(self.n, &self.beta)
        })
    }
}

/// rigorous integer lower bounds (l_N, l_E) on log2 N_* and log2 E_* (n >= 2, beta >= 1): the formulas of
/// `uniform_caps` with lg(x) = bits(x) - 1 <= log2 x, log2(ab) = log2 a + log2 b, log2(a^k) = k log2 a,
/// isqrt(x) + 1 >= sqrt(x), (x + 1)^k >= x^k
pub fn caps_log2_lower(n: usize, beta: &Z) -> (u64, u64) {
    let lg = |x: &Z| x.bits() - 1;
    let n64 = n as u64;
    let la = lg(&(Z::one() + beta));
    let ln = lg(&Z::from(n64));
    let lf1 = lg(&factorial(n - 1));
    let llam = ln + n64 * la;
    let lx1 = lf1 + (n64 - 1) * (1 + llam);
    let laq = 1 + llam / 2;
    let llamq = ln + n64 * laq;
    let lx2 = lf1 + (n64 - 1) * (1 + llamq);
    let lx3 = ln + laq + lx2;
    let lx4 = 2 * ln + laq + 2 * lx2;
    let linv_xi = (n64 - 1) * (2 * ln + (n64 - 1) * la + 2 * lx1);
    let linv_nu = 2 * (n64 - 1) * lx3 + lx4;
    let linv_delta = 1 + lg(&Z::from(2 * n64 + 1)) + n64 * llam;
    let lh = 1 + llam + lx1;
    let lr = lh + linv_delta + (linv_xi + linv_nu) / 2;
    (ln + n64 * lr, lg(&factorial(n)) + n64 * lr)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Orders {
    /// the default: one order per class of Lambda(B), filters, interleaved descents (auto.rs)
    Auto,
    All,
    Proper,
    Explicit(Vec<Vec<usize>>),
}

/// progress callback: (component, number of components, done, total, unit), where unit is "linear order"
/// (orders all / proper: index of the order being tried) or "descent task" (auto: tasks finished or dropped)
pub type Progress<'a> = &'a mut dyn FnMut(usize, usize, usize, usize, &str);

pub(crate) fn py_tuple(v: &[usize]) -> String {
    match v.len() {
        1 => format!("({},)", v[0]),
        _ => format!("({})", v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ")),
    }
}

fn decide_connected(
    b: &Mat,
    orders: &Orders,
    mut progress: Option<&mut dyn FnMut(usize, usize, &str)>,
    ctx: &mut Ctx,
) -> DecideResult {
    let n = b.len();
    let t0 = now_secs();
    let mk = |answer: &'static str, reason: String, cert: Option<Certificate>, stats: Vec<(&'static str, u64)>| DecideResult {
        answer,
        reason,
        certificate: cert,
        components: None,
        stats,
        seconds: now_secs() - t0,
        verified: None,
    };
    if is_acyclic(b) {
        return mk("YES", "the quiver is acyclic".into(), Some(Certificate::AcyclicInput { acyclic: b.clone() }), vec![]);
    }
    if *orders == Orders::Auto {
        return match progress {
            Some(p) => auto::decide_auto(b, ctx, Some(&mut |d, t| p(d, t, "descent task"))),
            None => auto::decide_auto(b, ctx, None),
        };
    }
    let beta = max_abs_entry(b);
    let caps = std::rc::Rc::new(Caps::new(n, &beta));
    let (ords, total): (Box<dyn Iterator<Item = Vec<usize>>>, usize) = match orders {
        Orders::All => {
            let t = (1..=n).product::<usize>();
            (Box::new(Perms::new(n)), t)
        }
        Orders::Proper => {
            let o = proper_rotations(b);
            if o.is_empty() {
                return mk("NO", "no proper cyclic ordering (Neville)".into(), None, vec![("proper_orders", 0)]);
            }
            let t = o.len();
            (Box::new(o.into_iter()), t)
        }
        Orders::Explicit(o) => (Box::new(o.clone().into_iter()), o.len()),
        Orders::Auto => unreachable!(),
    };
    // stats: orders, unit, none, wild, descents, obtuse, stuck, zero, cap
    let mut st = [0u64; 9];
    let names = ["orders", "unit", "none", "wild", "descents", "obtuse", "stuck", "zero", "cap"];
    let stats_of = |st: &[u64; 9]| names.iter().zip(st.iter()).map(|(k, v)| (*k, *v)).collect::<Vec<_>>();
    let mut unit = false;
    for o in ords {
        st[0] += 1;
        if let Some(p) = progress.as_mut() {
            p(st[0] as usize, total, "linear order");
        }
        if st[0] > 1 {
            prof::dump_tag(&format!("before order #{} {:?}", st[0], o));
        }
        let mut od = {
            let _t = prof::timer("order_new");
            ExactOrder::new(b, &o, ctx)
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
        let grid = {
            let _t = prof::timer("grid");
            od.grid(ctx)
        };
        for s in grid {
            let (kind, g) = {
                let _t = prof::timer("descent");
                descent(&mut od, &s, &caps)
            };
            st[4] += 1;
            st[match kind {
                DescentKind::Obtuse => 5,
                DescentKind::Stuck => 6,
                DescentKind::Zero => 7,
                DescentKind::Cap => 8,
            }] += 1;
            if kind != DescentKind::Obtuse {
                continue;
            }
            let wr = {
                let _t = prof::timer("walk");
                walk(&mut od, &g, &s)
            };
            if let Some(mut cert) = wr {
                let _t = prof::timer("mutation_path");
                match mutation_path(b, &cert.order, &cert.c_vectors) {
                    Ok((path, end)) => {
                        cert.path = path;
                        cert.path_end = end;
                    }
                    Err(e) => panic!("{}", e),
                }
                let reason = format!("certificate at order {}, s = {}", py_tuple(&od.order), cert.s);
                return mk("YES", reason, Some(Certificate::CVectors(cert)), stats_of(&st));
            }
        }
    }
    if unit && beta <= z(2) {
        let fs = {
            let _t = prof::timer("finite_search");
            finite_search(b)
        };
        if let Some((path, acyclic)) = fs {
            return mk(
                "YES",
                "finite mutation class with an acyclic quiver".into(),
                Some(Certificate::MutationPath { path, acyclic }),
                stats_of(&st),
            );
        }
    }
    let why = if *orders == Orders::All {
        "no order gives a certificate"
    } else {
        "no certificate at the given orders (not a proof of NO)"
    };
    mk("NO", why.into(), None, stats_of(&st))
}

/// Decide mutation-acyclicity of the quiver B (skew-symmetric integer matrix) exactly; always "YES" or "NO".
/// orders = Auto (default) gives the guaranteed decision fastest: one order per class of Lambda(B) (write-up Theorem P,
/// Corollary cor:Lambda), interleaved descents with the n+1 rejection rule and Corollary R2, and rigorous NO filters.
/// All tries all n! orders (guaranteed, slower). Proper (rotations of proper cyclic orderings) is a heuristic: its NO
/// answers are not proved. With `verify`, every YES certificate is re-checked independently (an error is returned
/// if a check fails, which would be a bug). Spectral data and grids are cached by Coxeter polynomial for the duration
/// of the call (the reference's per-call caches).
pub fn decide(b: &Mat, orders: &Orders, verify: bool, mut progress: Option<Progress>) -> Result<DecideResult, String> {
    check_skew(b)?;
    let t0 = now_secs();
    let mut ctx = Ctx::new();
    let comps = components(b);
    let check = |bc: &Mat, r: &mut DecideResult| -> Result<(), String> {
        if verify && r.yes() {
            let _t = prof::timer("verify");
            let (ok, msg) = verify::verify_certificate(bc, r.certificate.as_ref().unwrap());
            if !ok {
                return Err(format!("certificate check failed: {}", msg));
            }
            r.verified = Some(msg);
        }
        Ok(())
    };
    if comps.len() == 1 {
        let mut r = match progress.as_mut() {
            Some(p) => decide_connected(b, orders, Some(&mut |i, t, u| p(0, 1, i, t, u)), &mut ctx),
            None => decide_connected(b, orders, None, &mut ctx),
        };
        check(b, &mut r)?;
        return Ok(r);
    }
    if let Orders::Explicit(_) = orders {
        return Err("explicit orders are only supported for connected quivers".into());
    }
    let nc = comps.len();
    let mut results = vec![];
    for (ci, comp) in comps.into_iter().enumerate() {
        let bc: Mat = comp.iter().map(|&i| comp.iter().map(|&j| b[i][j].clone()).collect()).collect();
        let mut r = match progress.as_mut() {
            Some(p) => decide_connected(&bc, orders, Some(&mut |i, t, u| p(ci, nc, i, t, u)), &mut ctx),
            None => decide_connected(&bc, orders, None, &mut ctx),
        };
        check(&bc, &mut r)?;
        results.push((comp, r));
    }
    let ans = if results.iter().any(|(_, r)| !r.yes()) { "NO" } else { "YES" };
    Ok(DecideResult {
        answer: ans,
        reason: "disconnected: decided componentwise".into(),
        certificate: None,
        components: Some(results),
        stats: vec![],
        seconds: now_secs() - t0,
        verified: None,
    })
}

/// sorted reflection classes of the acyclic quivers reached (one per component)
pub fn acyclic_classes(r: &DecideResult) -> Vec<Vec<Z>> {
    let mut out: Vec<Vec<Z>> = match &r.components {
        Some(cs) => cs.iter().map(|(_, rc)| reflection_class(rc.certificate.as_ref().unwrap().acyclic())).collect(),
        None => vec![reflection_class(r.certificate.as_ref().unwrap().acyclic())],
    };
    out.sort();
    out
}

// =====================================================================================================================
// reporting and self-test
// =====================================================================================================================

pub fn fmt_tuple(v: &[Z]) -> String {
    match v.len() {
        1 => format!("({},)", v[0]),
        _ => format!("({})", v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ")),
    }
}

pub fn fmt_list<T: std::fmt::Display>(v: &[T]) -> String {
    format!("[{}]", v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", "))
}

fn fmt_mat(m: &Mat) -> String {
    m.iter().map(|r| format!("    {}", fmt_list(r))).collect::<Vec<_>>().join("\n")
}

/// the human-readable report (same layout as the Python reference)
pub fn report(b: &Mat, r: &DecideResult) -> String {
    let mut lines = vec![format!("answer : {}", r.answer), format!("reason : {}", r.reason)];
    lines.push(format!("time   : {:.2} s", r.seconds));
    if let Some(cs) = &r.components {
        for (comp, rc) in cs {
            lines.push(format!("component {}:", fmt_list(comp)));
            let bc: Mat = comp.iter().map(|&i| comp.iter().map(|&j| b[i][j].clone()).collect()).collect();
            for l in report(&bc, rc).split('\n') {
                lines.push(format!("  {}", l));
            }
        }
        return lines.join("\n");
    }
    if let Some(c) = &r.certificate {
        let a = c.acyclic();
        let n = a.len();
        lines.push(format!("acyclic quiver (topologically labelled), upper tuple {}:", fmt_tuple(&upper(a))));
        lines.push(fmt_mat(a));
        if n <= 6 {
            lines.push(format!("reflection class representative: {}", fmt_tuple(&reflection_class(a))));
        }
        match c {
            Certificate::CVectors(cv) => {
                lines.push(format!(
                    "order sigma (0-based; row a <-> vertex sigma[a]): {},  m = {},  s = {}",
                    py_tuple(&cv.order),
                    cv.m,
                    cv.s
                ));
                lines.push("c-vectors (rows, in simple-root coordinates of the acyclic quiver):".into());
                lines.push(fmt_mat(&cv.c_vectors));
                lines.push(format!(
                    "mutation sequence to an acyclic quiver (0-based vertices, left to right): {}",
                    fmt_list(&cv.path)
                ));
                lines.push(format!("acyclic quiver reached, upper tuple {}", fmt_tuple(&upper(&cv.path_end))));
            }
            Certificate::MutationPath { path, .. } => {
                lines.push(format!("mutation sequence (0-based vertices, applied left to right): {}", fmt_list(path)));
            }
            _ => {}
        }
        let (ok, msg) = verify::verify_certificate(b, c);
        lines.push(format!("independent check: {} ({})", if ok { "OK" } else { "FAILED" }, msg));
    }
    lines.join("\n")
}

fn zs(v: &[i64]) -> Vec<Z> {
    v.iter().map(|&x| z(x)).collect()
}

/// the self-test of the Python reference (same cases; the random rank-4 cases are the ones Python's random.Random(7)
/// generates, listed explicitly)
pub fn selftest(verbose: bool, orders: &Orders) -> bool {
    let mut fails = 0;
    let mut total = 0;
    let mut check = |name: &str, b: &Mat, expect: &str, cls: Option<Vec<Z>>, show: bool| {
        total += 1;
        let t = now_secs();
        let r = decide(b, orders, true, None);
        let (got, ok) = match &r {
            Ok(r) => {
                let mut ok = r.answer == expect;
                if ok {
                    if let Some(c) = &cls {
                        ok = acyclic_classes(r) == vec![c.clone()];
                    }
                }
                (r.answer.to_string(), ok)
            }
            Err(e) => (format!("ERROR {}", e), false),
        };
        if !ok {
            fails += 1;
        }
        if verbose && (show || !ok) {
            println!(
                "  {:<4} {:<30} expect {:<3} got {:<3} {:6.2}s",
                if ok { "ok" } else { "FAIL" },
                name,
                expect,
                got,
                now_secs() - t
            );
        }
        ok
    };
    let fu = |v: &[i64]| from_upper(&zs(v)).unwrap();
    if verbose {
        println!("Fomin-Neville pair, Markov quiver, worked example:");
    }
    check("FN Q (1,2,-2,0,-2,2)", &fu(&[1, 2, -2, 0, -2, 2]), "NO", None, true);
    check("FN Q' (-1,2,0,0,-2,-2)", &fu(&[-1, 2, 0, 0, -2, -2]), "YES", None, true);
    check("Markov (2,-2,2)", &fu(&[2, -2, 2]), "NO", None, true);
    let b0 = fu(&[2, 1, 0, 3, 1, 2]);
    let mut bm = b0.clone();
    for k in [1, 3, 0, 2, 1] {
        bm = mutate(&bm, k);
    }
    check("mutated (0,7,-110,-5,79,-379)", &bm, "YES", Some(reflection_class(&b0)), true);
    if verbose {
        println!("rank 3: cyclic triangles (x,y,z), 1 <= x <= y <= z <= 4, vs BBH:");
    }
    let (mut c3, mut f3) = (0, 0);
    for x in 1..5i64 {
        for y in x..5 {
            for zz in y..5 {
                for q in [[x, -zz, y], [x, -y, zz]] {
                    let expect = if x >= 2 && x * x + y * y + zz * zz - x * y * zz <= 4 { "NO" } else { "YES" };
                    c3 += 1;
                    if !check(&format!("{:?}", q), &fu(&q), expect, None, false) {
                        f3 += 1;
                    }
                }
            }
        }
    }
    if verbose {
        println!("  {} checks, {} failures", c3, f3);
        println!("random mutation sequences of acyclic quivers (n = 4):");
    }
    // (trial, B0 upper, mutation sequence) from Python's random.Random(7); trial 4 ends acyclic and is skipped
    let rnd: [(usize, [i64; 6], [usize; 5]); 6] = [
        (0, [2, 1, 3, 0, 0, 0], [2, 0, 1, 0, 0]),
        (1, [3, 3, 0, 1, 0, 3], [0, 0, 1, 0, 3]),
        (2, [0, 1, 0, 1, 2, 3], [1, 0, 2, 1, 0]),
        (3, [1, 2, 0, 0, 0, 1], [3, 3, 2, 3, 3]),
        (4, [2, 2, 1, 1, 1, 0], [2, 3, 2, 3, 2]),
        (5, [0, 0, 3, 1, 2, 1], [3, 3, 0, 0, 2]),
    ];
    let (mut cr, mut fr) = (0, 0);
    for (trial, up, seq) in rnd.iter() {
        let b0 = fu(up);
        let mut bm = b0.clone();
        for &k in seq {
            bm = mutate(&bm, k);
        }
        if is_acyclic(&bm) {
            continue;
        }
        cr += 1;
        if !check(&format!("random {}", trial), &bm, "YES", Some(reflection_class(&b0)), true) {
            fr += 1;
        }
    }
    if verbose {
        println!("  {} checks, {} failures", cr, fr);
    }
    drop(check);
    if verbose {
        println!("SELFTEST: {} checks, {} failures", total, fails);
    }
    fails == 0
}
