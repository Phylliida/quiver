//! Data for one linear order: companion, Coxeter matrix, characteristic polynomial, the dominant eigenvalue rho
//! (exact, see rho.rs), eigen-functionals and eigenvectors in Q(rho), the rational grid, Gelfand bounds and the
//! certificate window.

use crate::arith::*;
use crate::quiver::*;
use crate::rho::Rho;
use num_traits::{One, Signed, Zero};
use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

thread_local! {
    static CYC: RefCell<HashMap<usize, Poly>> = RefCell::new(HashMap::new());
}

pub fn cyclotomic(d: usize) -> Poly {
    if let Some(p) = CYC.with(|c| c.borrow().get(&d).cloned()) {
        return p;
    }
    let mut p = vec![Z::zero(); d + 1];
    p[0] = z(-1);
    p[d] = Z::one();
    for e in 1..d {
        if d % e == 0 {
            let (q, r) = pdivmod_monic(&p, &cyclotomic(e));
            assert!(r.is_empty(), "cyclotomic division");
            p = q;
        }
    }
    CYC.with(|c| c.borrow_mut().insert(d, p.clone()));
    p
}

/// Euler's totient (the degree of the d-th cyclotomic polynomial)
fn totient(mut d: usize) -> usize {
    let mut r = d;
    let mut p = 2;
    while p * p <= d {
        if d % p == 0 {
            while d % p == 0 {
                d /= p;
            }
            r -= r / p;
        }
        p += 1;
    }
    if d > 1 {
        r -= r / d;
    }
    r
}

/// remove all cyclotomic factors; phi(d) >= sqrt(d/2), so d <= 2 n^2 suffices. Same divisions in the same order as
/// the reference; the cyclotomic polynomials of degree phi(d) > n (which the reference builds and skips) are not built.
pub fn strip_cyclotomic(f: &[Z]) -> Poly {
    let mut g = f.to_vec();
    let n = f.len() - 1;
    for d in 1..(2 * n * n + 3) {
        if totient(d) > n {
            continue;
        }
        let c = cyclotomic(d);
        if c.len() - 1 > n {
            continue;
        }
        while g.len() >= c.len() {
            let (q, r) = pdivmod_monic(&g, &c);
            if !r.is_empty() {
                break;
            }
            g = q;
        }
    }
    g
}

/// g / gcd(g, g') for a monic integer polynomial g; the result is monic with integer coefficients. The gcd is the
/// primitive one from integer pseudo-remainders (Gauss's lemma: it divides g in Z[x], with leading coefficient 1 since
/// g is monic), so the quotient is the reference's (rational gcd) exactly.
pub fn squarefree_part(g: &[Z]) -> Poly {
    let mut a = primitive(g.to_vec());
    let mut b = primitive(pderiv(g));
    while !b.is_empty() {
        let r = prem(&a, &b).0;
        a = b;
        b = primitive(r);
    }
    if is_neg(a.last().unwrap()) {
        a = pneg(&a);
    }
    if a.len() <= 1 {
        return g.to_vec();
    }
    assert!(a.last().unwrap().is_one(), "squarefree_part: the primitive gcd of a monic g is monic");
    let (q, r) = pdivmod_monic(g, &a);
    assert!(r.is_empty(), "squarefree_part: gcd does not divide");
    q
}

/// the pseudo-remainder: (r, s) with r = lc(b)^s a mod b (b nonzero), s the number of reduction steps
fn prem(a: &[Z], b: &[Z]) -> (Poly, u64) {
    let lcb = b.last().unwrap().clone();
    let mut r = a.to_vec();
    let mut steps = 0u64;
    while !r.is_empty() && r.len() >= b.len() {
        let d = r.len() - b.len();
        let lcr = r.last().unwrap().clone();
        // r <- lc(b) r - lc(r) x^d b (the leading coefficient cancels)
        let mut t: Poly = r.iter().map(|c| c * &lcb).collect();
        for (i, c) in b.iter().enumerate() {
            t[i + d] -= &lcr * c;
        }
        r = ptrim(t);
        steps += 1;
    }
    (r, steps)
}

/// the reference's squarefree part with rational gcds (slower; kept for the tests)
pub fn squarefree_part_q(g: &[Z]) -> Poly {
    let d = qgcd(&to_q(g), &to_q(&pderiv(g)));
    if d.len() <= 1 {
        return g.to_vec();
    }
    let (q, r) = qdivmod(&to_q(g), &d);
    assert!(r.is_empty());
    q.iter()
        .map(|x| {
            assert!(x.d.is_one(), "squarefree_part: non-integral");
            x.n.clone()
        })
        .collect()
}

pub fn sturm_sequence(h: &[Z]) -> Vec<QPoly> {
    let mut seq = vec![to_q(h), to_q(&pderiv(h))];
    while seq.last().unwrap().len() > 1 {
        let r = qdivmod(&seq[seq.len() - 2], &seq[seq.len() - 1]).1;
        if r.is_empty() {
            break;
        }
        seq.push(r.iter().map(|x| x.neg()).collect());
    }
    seq
}

fn sign_changes(seq: &[QPoly], x: &Q) -> i64 {
    let vals: Vec<i32> = seq.iter().map(|p| qsign_at(p, x)).filter(|&s| s != 0).collect();
    vals.windows(2).filter(|w| (w[0] > 0) != (w[1] > 0)).count() as i64
}

/// p divided by the gcd of its coefficients (a positive number)
fn primitive(p: Poly) -> Poly {
    use num_integer::Integer;
    let mut g = Z::zero();
    for c in &p {
        g = g.gcd(c);
        if g.is_one() {
            return p;
        }
    }
    if g.is_zero() {
        p
    } else {
        p.iter().map(|c| c / &g).collect()
    }
}

/// the reference's Sturm sequence (h, h', -rem, ...) with every member scaled by a positive rational to a primitive
/// integer polynomial: the pseudo-remainder lc(b)^s rem(a, b) times sgn(lc(b))^s is a positive multiple of rem(a, b).
/// Positive factors change no sign at any point, so the sign variations (and every root count) are the reference's.
pub fn sturm_sequence_int(h: &[Z]) -> Vec<Poly> {
    let mut seq: Vec<Poly> = vec![primitive(h.to_vec()), primitive(pderiv(h))];
    while seq.last().unwrap().len() > 1 {
        let (a, b) = (&seq[seq.len() - 2], &seq[seq.len() - 1]);
        let lcb = b.last().unwrap().clone();
        let (r, steps) = prem(a, b);
        if r.is_empty() {
            break;
        }
        // r = lc(b)^steps rem(a, b); the next member is -rem(a, b)
        let flip = is_neg(&lcb) && steps % 2 == 1;
        let next = if flip { r } else { pneg(&r) };
        seq.push(primitive(next));
    }
    seq
}

/// sign of p(x) for an integer polynomial p and a rational x = a / b (b > 0): sign of sum_i c_i a^i b^(d-i)
fn zsign_at(p: &[Z], x: &Q) -> i32 {
    if p.is_empty() {
        return 0;
    }
    let mut r = p.last().unwrap().clone();
    let mut bp = Z::one();
    for c in p.iter().rev().skip(1) {
        bp *= &x.d;
        r = r * &x.n + c * &bp;
    }
    sgn(&r)
}

fn sign_changes_int(seq: &[Poly], x: &Q) -> i64 {
    let vals: Vec<i32> = seq.iter().map(|p| zsign_at(p, x)).filter(|&s| s != 0).collect();
    vals.windows(2).filter(|w| (w[0] > 0) != (w[1] > 0)).count() as i64
}

/// isolating interval (lo, hi) with dyadic endpoints for the largest real root of h, if that root is > 1 (the
/// reference's bisection; the Sturm counts come from the integer sequence and are the same)
pub fn largest_root_above_one(h: &[Z]) -> Option<(Q, Q)> {
    let seq = sturm_sequence_int(h);
    largest_root_with(h, |x| sign_changes_int(&seq, x))
}

/// the same with the reference's rational Sturm sequence (slower; kept for the tests)
pub fn largest_root_above_one_q(h: &[Z]) -> Option<(Q, Q)> {
    let seq = sturm_sequence(h);
    largest_root_with(h, |x| sign_changes(&seq, x))
}

fn largest_root_with(h: &[Z], var: impl Fn(&Q) -> i64) -> Option<(Q, Q)> {
    let mut mx = Z::zero();
    for c in &h[..h.len() - 1] {
        if c.abs() > mx {
            mx = c.abs();
        }
    }
    let b = Q::int(Z::one() + mx);
    let count = |a: &Q, b: &Q| var(a) - var(b);
    if count(&Q::one(), &b) == 0 {
        return None;
    }
    let (mut lo, mut hi) = (Q::one(), b);
    let two = Q::from_i(2);
    while count(&lo, &hi) > 1 {
        let mid = lo.add(&hi).div(&two);
        if count(&mid, &hi) >= 1 {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    Some((lo, hi))
}

/// exact Schur-Cohn test: all roots of f(rho x)/(x - 1) lie in the open unit disk, i.e. rho is a simple root of f and
/// every other root has modulus < rho
pub fn strictly_dominant(f: &[Z], r: &mut Rho) -> bool {
    let n = f.len() - 1;
    let ff: Vec<Poly> = (0..=n)
        .map(|i| {
            if f[i].is_zero() {
                vec![]
            } else {
                let mut p = vec![Z::zero(); i + 1];
                p[i] = f[i].clone();
                p
            }
        })
        .collect();
    let mut qs: Vec<Poly> = vec![vec![]; n];
    qs[n - 1] = ff[n].clone();
    for i in (1..n).rev() {
        qs[i - 1] = padd(&ff[i], &qs[i]);
    }
    if r.sign(&padd(&ff[0], &qs[0])) != 0 {
        return false;
    }
    let mut a: Vec<Poly> = qs.iter().map(|q| r.reduce(q)).collect();
    while a.len() > 1 {
        let d = a.len() - 1;
        let a0 = a[0].clone();
        let ad = a[d].clone();
        if r.sign(&pmul(&psub(&ad, &a0), &padd(&ad, &a0))) <= 0 {
            return false;
        }
        a = (0..d).map(|i| r.reduce(&psub(&pmul(&ad, &a[i + 1]), &pmul(&a0, &a[d - 1 - i])))).collect();
    }
    true
}

// =====================================================================================================================
// outward-rounded dyadic interval matrices: entries [lo, hi] are integer numerators over the fixed denominator 2^P
// (the same arithmetic as the Python reference, which rounds to multiples of 2^-P after every product and sum)
// =====================================================================================================================

type IvMat = Vec<Vec<(Z, Z)>>;

fn ivmat_mul_scaled(x: &IvMat, y: &IvMat, p: u64) -> IvMat {
    let n = x.len();
    let m = y[0].len();
    let l = y.len();
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let mut row = Vec::with_capacity(m);
        for j in 0..m {
            let mut lo = Z::zero();
            let mut hi = Z::zero();
            for k in 0..l {
                let a = &x[i][k];
                let b = &y[k][j];
                let p0 = &a.0 * &b.0;
                let p1 = &a.0 * &b.1;
                let p2 = &a.1 * &b.0;
                let p3 = &a.1 * &b.1;
                let mut mn = &p0;
                let mut mx = &p0;
                for q in [&p1, &p2, &p3] {
                    if q < mn {
                        mn = q;
                    }
                    if q > mx {
                        mx = q;
                    }
                }
                lo += mn >> p; // floor(mn / 2^P)
                hi += -((-mx) >> p); // ceil(mx / 2^P)
            }
            row.push((lo, hi));
        }
        out.push(row);
    }
    out
}

fn ivmat_norm_scaled(x: &IvMat) -> Z {
    let mut best: Option<Z> = None;
    for row in x {
        let mut s = Z::zero();
        for e in row {
            let a = e.0.abs();
            let b = e.1.abs();
            s += if a >= b { a } else { b };
        }
        if best.as_ref().map_or(true, |b| s > *b) {
            best = Some(s);
        }
    }
    best.unwrap_or_default()
}

fn iv_div(a: &(Q, Q), b: &(Q, Q)) -> (Q, Q) {
    assert!(b.0.sign() > 0 || b.1.sign() < 0, "iv_div by an interval containing 0");
    // unnormalized quotients (same values; no gcds)
    let qs = [a.0.rdiv(&b.0), a.0.rdiv(&b.1), a.1.rdiv(&b.0), a.1.rdiv(&b.1)];
    let mut mn = qs[0].clone();
    let mut mx = qs[0].clone();
    for q in &qs[1..] {
        if *q < mn {
            mn = q.clone();
        }
        if *q > mx {
            mx = q.clone();
        }
    }
    (mn, mx)
}

/// floor(x 2^P)
fn rd_scaled(x: &Q, p: u64) -> Z {
    Q::raw(&x.n << p, x.d.clone()).floor()
}
/// ceil(x 2^P)
fn ru_scaled(x: &Q, p: u64) -> Z {
    Q::raw(&x.n << p, x.d.clone()).ceil()
}

/// the least m >= 0 with L ratio^m > U (L, U > 0, ratio > 1): the number of passes of
/// `while val <= U: val *= ratio` starting from val = L. Exact (integer cross products).
pub fn steps_above(l: &Q, u: &Q, ratio: &Q) -> usize {
    use crate::fast::{Iv, F};
    use std::cmp::Ordering;
    if !(is_pos(&l.n) && is_pos(&u.n) && ratio.n > ratio.d) {
        return steps_above_exact(l, u, ratio);
    }
    // walk m = 0, 1, 2, ... with rigorous floating enclosures of L ratio^m; exact test only when too close to call
    let lv = Iv::from_q(&l.n, &l.d);
    let uv = Iv::from_q(&u.n, &u.d);
    let rv = Iv::from_q(&ratio.n, &ratio.d);
    let mut cross: Option<(Z, Z)> = None;
    let mut val = lv;
    for m in 0..20000usize {
        if F::cmp(val.lo, uv.hi) == Ordering::Greater {
            return m;
        }
        if F::cmp(val.hi, uv.lo) != Ordering::Greater {
            val = Iv::mul(val, rv);
            continue;
        }
        // too close: exact test at this m
        if cross.is_none() {
            cross = Some((&u.n * &l.d, &l.n * &u.d));
        }
        let (a, bv) = cross.as_ref().unwrap();
        if bv * num_traits::pow(ratio.n.clone(), m) > a * num_traits::pow(ratio.d.clone(), m) {
            return m;
        }
        val = Iv::mul(val, rv);
    }
    steps_above_exact(l, u, ratio)
}

/// least m >= 0 with L ratio^m > U, from rigorous floating enclosures of L, U, ratio (all > 0, ratio > 1); the exact
/// values (from `exact`) are used only at an m where the enclosures cannot decide
pub fn steps_above_iv(lf: crate::fast::Iv, uf: crate::fast::Iv, rf: crate::fast::Iv, ratio: &Q, exact: impl Fn() -> (Q, Q)) -> usize {
    use crate::fast::{Iv, F};
    use std::cmp::Ordering;
    if !(lf.lo.m > 0 && uf.lo.m > 0 && F::cmp(rf.lo, crate::fast::F::one()) == Ordering::Greater) {
        let (l, u) = exact();
        return steps_above(&l, &u, ratio);
    }
    let mut ex: Option<(Z, Z)> = None;
    let mut val = lf;
    for m in 0..20000usize {
        if F::cmp(val.lo, uf.hi) == Ordering::Greater {
            return m;
        }
        if F::cmp(val.hi, uf.lo) != Ordering::Greater {
            val = Iv::mul(val, rf);
            continue;
        }
        if ex.is_none() {
            let (l, u) = exact();
            ex = Some((&u.n * &l.d, &l.n * &u.d));
        }
        let (a, bv) = ex.as_ref().unwrap();
        if bv * num_traits::pow(ratio.n.clone(), m) > a * num_traits::pow(ratio.d.clone(), m) {
            return m;
        }
        val = Iv::mul(val, rf);
    }
    let (l, u) = exact();
    steps_above_exact(&l, &u, ratio)
}

/// exact version: exponential then binary search on integer cross products
pub fn steps_above_exact(l: &Q, u: &Q, ratio: &Q) -> usize {
    if !(is_pos(&l.n) && is_pos(&u.n) && ratio.n > ratio.d) {
        let mut m = 0;
        let mut val = l.clone();
        while val <= *u {
            val = val.mul(ratio);
            m += 1;
        }
        return m;
    }
    let a = &u.n * &l.d;
    let bv = &l.n * &u.d;
    let above = |m: usize| -> bool {
        &bv * num_traits::pow(ratio.n.clone(), m) > &a * num_traits::pow(ratio.d.clone(), m)
    };
    if above(0) {
        return 0;
    }
    let (mut lo, mut hi) = (0usize, 1usize);
    while !above(hi) {
        lo = hi;
        hi *= 2;
    }
    while hi - lo > 1 {
        let mid = lo + (hi - lo) / 2;
        if above(mid) {
            hi = mid;
        } else {
            lo = mid;
        }
    }
    hi
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OrderType {
    Unit,
    None,
    Wild,
}

pub struct Gel {
    pub theta: Q,
    pub c: Q,
    pub t: usize,
    pub kb: Q,
    /// floating enclosure of Kb C
    pub kbc_f: crate::fast::Iv,
}

pub struct ExactOrder {
    pub order: Vec<usize>,
    pub n: usize,
    pub u: Mat,
    pub c: Mat,
    pub ci: Mat,
    pub f: Poly,
    pub typ: OrderType,
    /// the dominant eigenvalue, shared by all orders with the same Coxeter polynomial within one top-level decide
    /// call (as in the reference's ExactOrder._spectral cache): refinements made for one order are seen by the others
    pub r: Option<Rc<RefCell<Rho>>>,
    pub lp: Vec<Poly>,
    pub lm: Vec<Poly>,
    pub yp: Vec<Poly>,
    pub ym: Vec<Poly>,
    pow: HashMap<i64, Mat>,
    gel: HashMap<i32, std::rc::Rc<Gel>>,
    /// window quantities that depend only on the order and the level: key -> (level at call, level after, value)
    abs_cache: AbsCache,
}

/// abs_lo with a cache keyed by the level: abs_lo(p) at level k returns the bound at level max(k, k_tight(p)) and
/// leaves the state there (tightness is monotone under refinement), so a cached call is replayed exactly
fn cached_abs_lo(r: &mut Rho, cache: &mut AbsCache, key: (u8, i32, usize), p: &[Z]) -> crate::fast::Iv {
    let k = r.k;
    if let Some((kc, ke, _, f)) = cache.get(&key) {
        if k == *kc || (*kc < *ke && k <= *ke) {
            let ke = *ke;
            let f = *f;
            while r.k < ke {
                r.refine();
            }
            return f;
        }
    }
    let v = r.abs_lo_raw(p);
    let f = dy_iv(&v);
    cache.insert(key, (k, r.k, v, f));
    f
}

/// key -> (level at call, level after, (numerator, e) of the value numerator / 2^e, floating enclosure)
pub struct AbsCache {
    n: usize,
    v: Vec<Option<(u64, u64, (Z, u64), crate::fast::Iv)>>,
}

impl AbsCache {
    fn new(n: usize) -> AbsCache {
        AbsCache { n, v: (0..10 * n.max(1)).map(|_| None).collect() }
    }
    fn idx(&self, key: &(u8, i32, usize)) -> usize {
        key.0 as usize * 2 * self.n + if key.1 > 0 { 0 } else { self.n } + key.2
    }
    fn get(&self, key: &(u8, i32, usize)) -> Option<&(u64, u64, (Z, u64), crate::fast::Iv)> {
        self.v[self.idx(key)].as_ref()
    }
    fn insert(&mut self, key: (u8, i32, usize), val: (u64, u64, (Z, u64), crate::fast::Iv)) {
        let i = self.idx(&key);
        self.v[i] = Some(val);
    }
}

impl std::ops::Index<&(u8, i32, usize)> for AbsCache {
    type Output = (u64, u64, (Z, u64), crate::fast::Iv);
    fn index(&self, key: &(u8, i32, usize)) -> &Self::Output {
        self.get(key).unwrap()
    }
}

fn dy(v: &(Z, u64)) -> Q {
    Q::new(v.0.clone(), Z::one() << v.1)
}

fn dy_iv(v: &(Z, u64)) -> crate::fast::Iv {
    crate::fast::Iv::from_fx(&v.0, &v.0, v.1)
}

/// abs_hi (no side effects) cached by level
fn cached_abs_hi(r: &mut Rho, cache: &mut AbsCache, key: (u8, i32, usize), p: &[Z]) -> crate::fast::Iv {
    let k = r.k;
    if let Some((kc, _, _, f)) = cache.get(&key) {
        if *kc == k {
            return *f;
        }
    }
    let v = r.abs_hi_raw(p);
    let f = dy_iv(&v);
    cache.insert(key, (k, k, v, f));
    f
}

/// spectral data of a Coxeter polynomial f: cyclotomic ('unit'), no strictly dominant real root > 1 ('none'), or the
/// exact dominant root rho
#[derive(Clone)]
pub enum Spec {
    Unit,
    None,
    Wild(Rc<RefCell<Rho>>),
}

/// caches shared within one top-level decide call (the reference's ExactOrder._spec_cache and _grid_cache, cleared at
/// the start of every top-level decide()): spectral data and the rational grid, keyed by the Coxeter polynomial
pub struct Ctx {
    /// keyed by (f, dominance): orders built with dominance = false (SELECT) get their own Rho, as in the reference
    spec: HashMap<(Vec<Z>, bool), Spec>,
    grid: HashMap<Vec<Z>, Vec<Q>>,
    /// recursion depth of decide (the 4-vertex subquiver filter decides subquivers with the same caches)
    pub depth: usize,
}

impl Default for Ctx {
    fn default() -> Self {
        Ctx::new()
    }
}

impl Ctx {
    pub fn new() -> Ctx {
        Ctx { spec: HashMap::new(), grid: HashMap::new(), depth: 0 }
    }

    /// 'unit', 'none', or the Rho of a strictly dominant real root rho > 1 of f; cached by (f, dominance). With
    /// dominance = false the largest real root rho > 1 is returned if it is a simple root of f, without the Schur-Cohn
    /// test (audit2 fix 6; SELECT uses this; such orders are never given to gelfand() or window(), which need the gap)
    pub fn spectral(&mut self, f: &[Z], dominance: bool) -> Spec {
        let key = (f.to_vec(), dominance);
        if let Some(s) = self.spec.get(&key) {
            return s.clone();
        }
        let _t = crate::prof::timer("spectral");
        let g = {
            let _t = crate::prof::timer("strip_cyclotomic");
            strip_cyclotomic(f)
        };
        let res = if g.len() <= 1 {
            Spec::Unit
        } else {
            let h = {
                let _t = crate::prof::timer("squarefree_part");
                squarefree_part(&g)
            };
            let iv = {
                let _t = crate::prof::timer("largest_root");
                largest_root_above_one(&h)
            };
            match iv {
                None => Spec::None,
                Some(iv) => {
                    let mut r = Rho::new(h, &iv.0, &iv.1);
                    // dominance: Schur-Cohn; without it, rho must still be a simple root of f (H5): f'(rho) != 0
                    let ok = if dominance { strictly_dominant(f, &mut r) } else { r.sign(&pderiv(f)) != 0 };
                    if ok {
                        Spec::Wild(Rc::new(RefCell::new(r)))
                    } else {
                        Spec::None
                    }
                }
            }
        };
        if self.spec.len() > 10000 {
            self.spec.clear();
            self.grid.clear();
        }
        self.spec.insert(key, res.clone());
        res
    }
}

impl ExactOrder {
    pub fn new(b: &Mat, order: &[usize], ctx: &mut Ctx) -> ExactOrder {
        ExactOrder::new_dom(b, order, ctx, true)
    }

    /// the reference's ExactOrder(B, order, dominance); dominance = false skips the Schur-Cohn test (SELECT)
    pub fn new_dom(b: &Mat, order: &[usize], ctx: &mut Ctx, dominance: bool) -> ExactOrder {
        let n = b.len();
        let u = companion(b, order);
        let c = coxeter(&u);
        let ci = coxeter_inverse(&u);
        let (f, bs) = fl_adjugate(&c);
        let mut pow = HashMap::new();
        pow.insert(0i64, identity(n));
        let mut od = ExactOrder {
            order: order.to_vec(),
            n,
            u,
            c,
            ci,
            f: f.clone(),
            typ: OrderType::None,
            r: None,
            lp: vec![],
            lm: vec![],
            yp: vec![],
            ym: vec![],
            pow,
            gel: HashMap::new(),
            abs_cache: AbsCache::new(n),
        };
        let rc = match ctx.spectral(&f, dominance) {
            Spec::Unit => {
                od.typ = OrderType::Unit;
                return od;
            }
            Spec::None => {
                od.typ = OrderType::None;
                return od;
            }
            Spec::Wild(rc) => rc,
        };
        let mut rg = rc.borrow_mut();
        let r: &mut Rho = &mut rg;
        // adj(rho I - c)_{ij} = sum_d (B_{n-1-d})_{ij} rho^d ;  rho^{n-1} adj(rho^{-1} I - c)_{ij} = sum_d (B_d)_{ij} rho^d
        let pp: Vec<Vec<Poly>> = (0..n)
            .map(|i| (0..n).map(|j| r.reduce(&ptrim((0..n).map(|d| bs[n - 1 - d][i][j].clone()).collect()))).collect())
            .collect();
        let pm: Vec<Vec<Poly>> = (0..n)
            .map(|i| (0..n).map(|j| r.reduce(&ptrim((0..n).map(|d| bs[d][i][j].clone()).collect()))).collect())
            .collect();
        fn nonzero_row(p: &[Vec<Poly>], r: &mut Rho) -> Vec<Poly> {
            for row in p {
                // any(R.sign(e) for e in row): short-circuit at the first nonzero
                for e in row {
                    if r.sign(e) != 0 {
                        return row.clone();
                    }
                }
            }
            panic!("StopIteration: no nonzero row");
        }
        fn nonzero_col(p: &[Vec<Poly>], r: &mut Rho) -> Vec<Poly> {
            let n = p.len();
            for j in 0..n {
                for i in 0..n {
                    if r.sign(&p[i][j]) != 0 {
                        return (0..n).map(|i| p[i][j].clone()).collect();
                    }
                }
            }
            panic!("StopIteration: no nonzero column");
        }
        od.lp = nonzero_row(&pp, r);
        od.yp = nonzero_col(&pp, r);
        od.lm = nonzero_row(&pm, r);
        od.ym = nonzero_col(&pm, r);
        // relative sign: chi_U(x, x) > 0 for lam_+ + lam_- = chi_U(x, -)
        let ui = inv_unitri(&od.u);
        let ph: Vec<Poly> = (0..n).map(|i| padd(&od.lp[i], &od.lm[i])).collect();
        let mut q: Poly = vec![];
        for j in 0..n {
            for k in 0..n {
                if !ui[j][k].is_zero() {
                    q = padd(&q, &pscale(&pmul(&ph[j], &ph[k]), &ui[j][k]));
                }
            }
        }
        let sq = r.sign(&q);
        drop(rg);
        // the reference sets self.R (and lam, y) before this test, so a 'none' order of this kind still has them
        // (SELECT uses its orders without checking the type)
        od.r = Some(rc);
        if sq == 0 {
            od.typ = OrderType::None;
            return od;
        }
        if sq < 0 {
            od.lm = od.lm.iter().map(|p| pneg(p)).collect();
        }
        od.typ = OrderType::Wild;
        od
    }

    /// the shared dominant eigenvalue (wild orders only)
    pub fn rho_rc(&self) -> Rc<RefCell<Rho>> {
        self.r.clone().expect("not a wild order")
    }

    /// c^m as an exact integer matrix (m may be negative); computed iteratively and cached
    pub fn power(&mut self, m: i64) -> &Mat {
        if !self.pow.contains_key(&m) {
            let step: i64 = if m > 0 { 1 } else { -1 };
            let mut j = m;
            while !self.pow.contains_key(&(j - step)) {
                j -= step;
            }
            let mut i = j;
            loop {
                let next = {
                    let mm = if m > 0 { &self.c } else { &self.ci };
                    mat_mul(mm, &self.pow[&(i - step)])
                };
                self.pow.insert(i, next);
                if i == m {
                    break;
                }
                i += step;
            }
        }
        &self.pow[&m]
    }

    /// 2n+1 rational values s_j with s_j^(8(2n+1)) in [rho^(8j-1), rho^(8j+1)], j = 0..2n (cached by f in ctx)
    pub fn grid(&mut self, ctx: &mut Ctx) -> Vec<Q> {
        if let Some(g) = ctx.grid.get(&self.f) {
            return g.clone();
        }
        let g = self.compute_grid();
        ctx.grid.insert(self.f.clone(), g.clone());
        g
    }

    fn compute_grid(&mut self) -> Vec<Q> {
        let n = self.n;
        let kk = (8 * (2 * n + 1)) as u32;
        let rc = self.rho_rc();
        let mut rg = rc.borrow_mut();
        let r: &mut Rho = &mut rg;
        let mut out = vec![Q::one()];
        for j in 1..=(2 * n) {
            let j = j as u32;
            let (tlo, thi) = loop {
                let tlo = r.hi().pow(8 * j - 1);
                let thi = r.lo().pow(8 * j + 1);
                if tlo < thi {
                    break (tlo, thi);
                }
                r.refine();
            };
            let mut a = Q::one();
            let mut b = r.hi();
            let two = Q::from_i(2);
            loop {
                let m = a.add(&b).div(&two);
                let v = m.pow(kk);
                if v < tlo {
                    a = m;
                } else if v > thi {
                    b = m;
                } else {
                    out.push(m);
                    break;
                }
            }
        }
        out
    }

    /// constants (theta, C, t, Kb) with theta < rho such that ||M^m v||_inf <= Kb C theta^m ||v without coord t||_inf
    /// for all m >= 0 and all v with lam(v) = 0, where (M, lam) = (c, lam_+) or (c^{-1}, lam_-)
    pub fn gelfand(&mut self, direction: i32) -> std::rc::Rc<Gel> {
        if let Some(g) = self.gel.get(&direction) {
            return g.clone();
        }
        let _t = crate::prof::timer("gelfand");
        let n = self.n;
        let (mm, lam) = if direction > 0 { (&self.c, &self.lp) } else { (&self.ci, &self.lm) };
        let rc = self.r.clone().unwrap();
        let mut rg = rc.borrow_mut();
        let r: &mut Rho = &mut rg;
        let nz: Vec<usize> = (0..n).filter(|&i| r.sign(&lam[i]) != 0).collect();
        // Python max(nz, key=...): keys evaluated in order, first maximum
        let mut t = usize::MAX;
        let mut tkey: Option<Q> = None;
        for &i in &nz {
            let kv = r.abs_lo(&lam[i]);
            if tkey.as_ref().map_or(true, |tk| kv > *tk) {
                t = i;
                tkey = Some(kv);
            }
        }
        let idx: Vec<usize> = (0..n).filter(|&i| i != t).collect();
        let mut p: u64 = 64;
        let _ts = crate::prof::timer("gel_setup");
        loop {
            r.refine_to(p + 16);
            let lt = r.bounds(&lam[t]);
            let mut ratio: HashMap<usize, (Q, Q)> = HashMap::new();
            for &i in &idx {
                let bi = r.bounds(&lam[i]);
                ratio.insert(i, iv_div(&bi, &lt));
            }
            let a: IvMat = idx
                .iter()
                .map(|&j| {
                    idx.iter()
                        .map(|&i| {
                            let mji = Q::int(mm[j][i].clone());
                            let mjt = Q::int(mm[j][t].clone());
                            let x0 = ratio[&i].0.rmul(&mjt);
                            let x1 = ratio[&i].1.rmul(&mjt);
                            let mx = Q::max_of(x0.clone(), x1.clone());
                            let mn = Q::min_of(x0, x1);
                            (rd_scaled(&mji.radd(&mx.neg()), p), ru_scaled(&mji.radd(&mn.neg()), p))
                        })
                        .collect()
                })
                .collect();
            let mut kb = Q::one();
            for &i in &idx {
                kb = kb.radd(&Q::max_of(ratio[&i].0.abs(), ratio[&i].1.abs()));
            }
            let rlo = r.lo();
            let mut s = a.clone();
            let mut pw: u32 = 1;
            let one = Z::one() << p;
            let floor_theta = Q::raw(Z::one(), one.clone());
            for _q in 1..(6 + p / 32) {
                let _tm = crate::prof::timer("gel_sq");
                s = ivmat_mul_scaled(&s, &s, p);
                drop(_tm);
                pw *= 2;
                let nnum = ivmat_norm_scaled(&s); // N = nnum / 2^P; ceil(N 2^(P pw)) = nnum 2^(P (pw - 1))
                let _ti = crate::prof::timer("gel_iroot");
                let theta = Q::max_of(
                    Q::new(iroot_ceil(&(&nnum << (p * (pw as u64 - 1))), pw), one.clone()),
                    floor_theta.clone(),
                );
                drop(_ti);
                if theta < rlo {
                    let _tc = crate::prof::timer("gel_C");
                    let mut cc = Q::one();
                    let m = idx.len();
                    let mut ab: IvMat = (0..m)
                        .map(|i| (0..m).map(|j| if i == j { (one.clone(), one.clone()) } else { (Z::zero(), Z::zero()) }).collect())
                        .collect();
                    // C = max(1, max_e ||A^e|| / theta^e), kept as unnormalized rationals (same values, no gcds)
                    let (mut tn, mut td) = (Z::one(), Z::one());
                    for _e in 1..pw {
                        ab = ivmat_mul_scaled(&ab, &a, p);
                        tn *= &theta.n;
                        td *= &theta.d;
                        let v = Q::raw(ivmat_norm_scaled(&ab) * &td, &one * &tn);
                        cc = Q::max_of(cc, v);
                    }
                    let kbc = kb.rmul(&cc);
                    let kbc_f = crate::fast::Iv::from_q(&kbc.n, &kbc.d);
                    let g = std::rc::Rc::new(Gel { theta, c: cc, t, kb, kbc_f });
                    self.gel.insert(direction, g.clone());
                    return g;
                }
            }
            p *= 2;
        }
    }

    /// (m_plus, m_minus) such that the sign patterns of C_m are constant for m >= m_plus and for m <= -m_minus;
    /// None if some needed quantity vanishes (this never happens at a seed order)
    pub fn window(&mut self, gi: &Mat) -> Option<(usize, usize)> {
        let n = self.n;
        let _t = crate::prof::timer("window");
        let git = transpose(gi);
        let mut norm_git: Option<Z> = None;
        for row in &git {
            let mut s = Z::zero();
            for x in row {
                s += x.abs();
            }
            if norm_git.as_ref().map_or(true, |b| s > *b) {
                norm_git = Some(s);
            }
        }
        let norm_git = Q::int(norm_git.unwrap());
        let mut out = [0usize; 2];
        for (di, &direction) in [1i32, -1].iter().enumerate() {
            let (lam, y) = if direction > 0 { (self.lp.clone(), self.yp.clone()) } else { (self.lm.clone(), self.ym.clone()) };
            let _tw = crate::prof::timer("win_w_signs");
            let w: Vec<Poly> = (0..n).map(|i| lin(&git[i], &y)).collect();
            {
                let rc = self.rho_rc();
                let mut rg = rc.borrow_mut();
                let r: &mut Rho = &mut rg;
                for wi in &w {
                    if r.sign(wi) == 0 {
                        return None;
                    }
                }
                for k in 0..n {
                    if r.sign(&lam[k]) == 0 {
                        return None;
                    }
                }
            }
            drop(_tw);
            let gel = self.gelfand(direction);
            let rc = self.rho_rc();
            let mut rg = rc.borrow_mut();
            let r: &mut Rho = &mut rg;
            let cache = &mut self.abs_cache;
            let mut den: Poly = vec![];
            for k in 0..n {
                den = padd(&den, &pmul(&lam[k], &y[k]));
            }
            let _t3 = crate::prof::timer("window_abs");
            let den_lo_f = cached_abs_lo(r, cache, (3, direction, 0), &den);
            let den_hi_f = cached_abs_hi(r, cache, (4, direction, 0), &den);
            let den_lo = dy(&cache[&(3, direction, 0)].2);
            let den_hi = dy(&cache[&(4, direction, 0)].2);
            let mut wmin_raw: Option<(Z, u64)> = None;
            for wi in &w {
                let v = r.abs_lo_raw(wi);
                // compare v.0 / 2^v.1 < m.0 / 2^m.1 exactly
                let less = match &wmin_raw {
                    None => true,
                    Some(m) => {
                        let e = v.1.max(m.1);
                        (&v.0 << (e - v.1)) < (&m.0 << (e - m.1))
                    }
                };
                if less {
                    wmin_raw = Some(v);
                }
            }
            let wmin_raw = wmin_raw.unwrap();
            let wmin = dy(&wmin_raw);
            drop(_t3);
            let _t5 = crate::prof::timer("window_kloop");
            let ratio = r.lo().div(&gel.theta);
            let mut mdir = 0usize;
            // floating enclosures first (exact rationals only when a comparison is too close to call)
            use crate::fast::Iv;
            let ratio_f = Iv::from_q(&ratio.n, &ratio.d);
            let pre_f = Iv::mul(Iv::from_z(&norm_git.n), gel.kbc_f);
            let wmin_f = dy_iv(&wmin_raw);
            for k in 0..n {
                // same calls, same order as the reference (abs_lo may refine)
                let alo_f = cached_abs_lo(r, cache, (0, direction, k), &lam[k]);
                let ahi_f = cached_abs_hi(r, cache, (1, direction, k), &lam[k]);
                let mut yh: Vec<(usize, Iv)> = Vec::with_capacity(n);
                for i in 0..n {
                    if i == gel.t {
                        continue;
                    }
                    yh.push((i, cached_abs_hi(r, cache, (2, direction, i), &y[i])));
                }
                let lk_f = Iv::mul(Iv::div_pos(alo_f, den_hi_f), wmin_f);
                let ahi_d = Iv::div_pos(ahi_f, den_lo_f);
                let mut rk_f: Option<Iv> = None;
                for (i, yf) in &yh {
                    let v = Iv::add(Iv::from_z(&Z::from((*i == k) as i64)), Iv::mul(ahi_d, *yf));
                    rk_f = Some(match rk_f {
                        None => v,
                        Some(m) => Iv::max(m, v),
                    });
                }
                let uk_f = Iv::mul(pre_f, rk_f.unwrap());
                let cache_ro: &AbsCache = &*cache;
                let exact = || {
                    // alo, ahi, Lk, rk, Uk exactly as in the reference (unnormalized rationals)
                    let alo = dy(&cache_ro[&(0, direction, k)].2).rdiv(&den_hi);
                    let ahi = dy(&cache_ro[&(1, direction, k)].2).rdiv(&den_lo);
                    let lk = alo.rmul(&wmin);
                    let mut rk: Option<Q> = None;
                    for (i, _) in &yh {
                        let yq = dy(&cache_ro[&(2, direction, *i)].2);
                        let v = Q::from_i((*i == k) as i64).radd(&ahi.rmul(&yq));
                        if rk.as_ref().map_or(true, |b| v > *b) {
                            rk = Some(v);
                        }
                    }
                    let uk = norm_git.rmul(&gel.kb).rmul(&gel.c).rmul(&rk.unwrap());
                    (lk, uk)
                };
                let _t2 = crate::prof::timer("steps_above");
                mdir = mdir.max(steps_above_iv(lk_f, uk_f, ratio_f, &ratio, exact));
            }
            out[di] = mdir;
        }
        Some((out[0], out[1]))
    }
}
