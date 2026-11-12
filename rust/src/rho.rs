//! The real algebraic number rho > 1, given by a monic squarefree integer polynomial h and a dyadic isolating
//! interval [L/2^k, H/2^k] with h(L/2^k) h(H/2^k) < 0. Elements of Q(rho) are integer polynomials in rho.
//!
//! The interval is refined by bisection only, so the interval at level k is a fixed function of k. Results elsewhere
//! (grid values, Gelfand constants, certificate windows) depend on the level reached, so every refinement happens
//! exactly as in the Python reference.
//!
//! Speed-up that keeps the level sequence identical: interval evaluation is monotone under refinement (each monomial
//! c x^i is monotone in x > 0, and the interval at a finer level is contained in the coarser one). So if the
//! enclosure at a coarser level k' <= k already decides the sign of p(rho), the enclosure at the current level k
//! decides it too, and `sign` returns at once without refining, exactly like the reference. `sign` therefore first
//! tries cached coarse levels (cheap: small numbers), then the current level, and refines only past the current level.

use crate::arith::*;
use num_traits::{One, Zero};

const TRY: usize = 48;
const FIRST_SNAP: u64 = 24;

#[derive(Clone)]
struct Pows {
    k: u64,
    /// lp[i] = L^i * 2^(k (d-1-i)), hp[i] = H^i * 2^(k (d-1-i)), i < d: numerators over the common denominator
    /// 2^(k (d-1)) of (L/2^k)^i and (H/2^k)^i.
    lp: Vec<Z>,
    hp: Vec<Z>,
}

impl Pows {
    fn new(k: u64, l: &Z, h: &Z, d: usize) -> Pows {
        let mut lp = Vec::with_capacity(d);
        let mut hp = Vec::with_capacity(d);
        let mut li = Z::one();
        let mut hi = Z::one();
        for i in 0..d {
            let sh = k * (d - 1 - i) as u64;
            lp.push(&li << sh);
            hp.push(&hi << sh);
            if i + 1 < d {
                li *= l;
                hi *= h;
            }
        }
        Pows { k, lp, hp }
    }

    /// numerator of the lower end of the enclosure of p(rho) (p reduced, len(p) <= d)
    #[inline]
    fn lo(&self, p: &[Z]) -> Z {
        let mut s = Z::zero();
        for (i, c) in p.iter().enumerate() {
            if is_pos(c) {
                s += c * &self.lp[i];
            } else if is_neg(c) {
                s += c * &self.hp[i];
            }
        }
        s
    }
    #[inline]
    fn hi(&self, p: &[Z]) -> Z {
        let mut s = Z::zero();
        for (i, c) in p.iter().enumerate() {
            if is_pos(c) {
                s += c * &self.hp[i];
            } else if is_neg(c) {
                s += c * &self.lp[i];
            }
        }
        s
    }
    /// +1 / -1 if the enclosure decides the sign, 0 otherwise
    #[inline]
    fn decide(&self, p: &[Z]) -> i32 {
        if is_pos(&self.lo(p)) {
            1
        } else if is_neg(&self.hi(p)) {
            -1
        } else {
            0
        }
    }
}

#[derive(Default, Debug, Clone)]
pub struct RhoStats {
    pub sign_calls: u64,
    pub snap_hits: u64,
    pub refines: u64,
    pub zero_tests: u64,
}

#[derive(Clone)]
pub struct Rho {
    pub h: Poly,
    pub d: usize,
    pub k: u64,
    pub l: Z,
    pub hh: Z,
    s_l: i32,
    cur: Option<Pows>,
    snaps: Vec<Pows>,
    next_snap: u64,
    pub stats: RhoStats,
    /// independent high-precision enclosure of rho: rho in (hp_a / 2^hp_p, hp_b / 2^hp_p) (never affects the level k)
    hp_p: u64,
    hp_a: Z,
    hp_b: Z,
    hp_pows: Option<(u64, Vec<(Z, Z)>)>,
}

/// sign of p(x / 2^s)
pub fn sgn_scaled(p: &[Z], x: &Z, s: u64) -> i32 {
    if p.is_empty() {
        return 0;
    }
    let e = p.len() - 1;
    // Horner: acc = p_e; acc = acc X + p_i 2^(s (e - i))
    let mut acc = p[e].clone();
    for i in (0..e).rev() {
        acc *= x;
        if !p[i].is_zero() {
            acc += &p[i] << (s * (e - i) as u64);
        }
    }
    sgn(&acc)
}

/// one Newton step for the root of h at scale s: x - h(x)/h'(x) (x = X / 2^s); None if h'(x) = 0
fn newton_step(h: &[Z], x: &Z, s: u64) -> Option<Z> {
    let e = h.len() - 1;
    // numerators: hn over 2^(s e), dn over 2^(s (e-1))
    let mut hn = h[e].clone();
    let mut dn = Z::zero();
    for i in (0..e).rev() {
        // simultaneous Horner: d = d x + b_old (both over 2^(s (e-1-i))), b = b x + h_i 2^(s (e-i))
        dn = &dn * x + &hn;
        hn = &hn * x + (&h[i] << (s * (e - i) as u64));
    }
    if dn.is_zero() {
        return None;
    }
    // h / h' = hn / (dn 2^s); in units of 2^-s: hn / dn
    Some(x - hn / dn)
}

impl Drop for Rho {
    fn drop(&mut self) {
        crate::prof::count("rho_sign_calls", self.stats.sign_calls);
        crate::prof::count("rho_snap_hits", self.stats.snap_hits);
        crate::prof::count("rho_refines", self.stats.refines);
        crate::prof::count("rho_zero_tests", self.stats.zero_tests);
        crate::prof::count("rho_final_k_sum", self.k);
    }
}

impl Rho {
    /// lo, hi: dyadic rationals (normalized) with h(lo) h(hi) < 0
    pub fn new(h: Poly, lo: &Q, hi: &Q) -> Rho {
        let d = h.len() - 1;
        // smallest k with lo 2^k and hi 2^k integers (denominators are powers of two)
        let k = lo.d.trailing_zeros().unwrap_or(0).max(hi.d.trailing_zeros().unwrap_or(0));
        assert!(lo.d == (Z::one() << lo.d.trailing_zeros().unwrap_or(0)), "dyadic");
        assert!(hi.d == (Z::one() << hi.d.trailing_zeros().unwrap_or(0)), "dyadic");
        let l = &lo.n * ((Z::one() << k) / &lo.d);
        let hh = &hi.n * ((Z::one() << k) / &hi.d);
        let mut next_snap = FIRST_SNAP;
        while next_snap <= k {
            next_snap *= 2;
        }
        let (hp_a, hp_b) = (l.clone(), hh.clone());
        let mut r = Rho {
            h,
            d,
            k,
            l,
            hh,
            s_l: 0,
            cur: None,
            snaps: vec![],
            next_snap,
            stats: RhoStats::default(),
            hp_p: k,
            hp_a,
            hp_b,
            hp_pows: None,
        };
        r.s_l = r.sgn_at_h(&r.l.clone());
        assert!(r.s_l != 0 && r.sgn_at_h(&r.hh.clone()) == -r.s_l, "Rho: not an isolating interval");
        r
    }

    /// sign of p(X/2^k) (numerator over 2^(k deg p))
    pub fn sgn_at(&self, p: &[Z], x: &Z) -> i32 {
        sgn_scaled(p, x, self.k)
    }

    fn sgn_at_h(&self, x: &Z) -> i32 {
        sgn_scaled(&self.h, x, self.k)
    }

    /// exact decision of the canonical enclosure at the current level: +1 / -1 if it decides the sign of p(rho),
    /// 0 otherwise (p reduced, nonempty)
    pub fn decide_current(&mut self, p: &[Z]) -> i32 {
        self.cur().decide(p)
    }

    pub fn s_l(&self) -> i32 {
        self.s_l
    }

    /// the high-precision enclosure (scale, a, b): rho in (a / 2^scale, b / 2^scale)
    pub fn hp(&self) -> (u64, &Z, &Z) {
        (self.hp_p, &self.hp_a, &self.hp_b)
    }

    fn hp_ok(&self, prec: u64) -> bool {
        ((&self.hp_b - &self.hp_a) << prec) <= (Z::one() << self.hp_p)
    }

    /// make the high-precision enclosure of rho at least `prec` bits accurate (width <= 2^-prec), by Newton steps
    /// verified exactly (sign change of h inside the previous enclosure), with bisection as the fallback
    pub fn hp_ensure(&mut self, prec: u64) {
        if self.hp_ok(prec) {
            return;
        }
        let _t = crate::prof::timer("hp_ensure");
        let target = prec + prec / 4 + 256;
        while !self.hp_ok(target) {
            let p = self.hp_p;
            let wbits = (&self.hp_b - &self.hp_a).bits();
            let acc = p.saturating_sub(wbits);
            let q = p.max((2 * acc + 64).min(target + 64));
            let sh = q - p;
            let mut ok = false;
            if acc >= 16 {
                let x0 = (&self.hp_a + &self.hp_b) << sh >> 1u32;
                if let Some(x1) = newton_step(&self.h, &x0, q) {
                    if let Some(x2) = newton_step(&self.h, &x1, q) {
                        let eb = (q as i64 - 2 * acc as i64 + 24).max(8) as u64;
                        if eb + 4 < q - acc {
                            let eps = Z::one() << eb;
                            let a2 = &x2 - &eps;
                            let b2 = &x2 + &eps;
                            let (pa, pb) = (&self.hp_a << sh, &self.hp_b << sh);
                            if a2 > pa
                                && b2 < pb
                                && sgn_scaled(&self.h, &a2, q) == self.s_l
                                && sgn_scaled(&self.h, &b2, q) == -self.s_l
                            {
                                self.hp_a = a2;
                                self.hp_b = b2;
                                self.hp_p = q;
                                ok = true;
                            }
                        }
                    }
                }
            }
            if !ok {
                // 16 exact bisection steps
                for _ in 0..16 {
                    let m = &self.hp_a + &self.hp_b;
                    self.hp_p += 1;
                    self.hp_a <<= 1u32;
                    self.hp_b <<= 1u32;
                    let sm = sgn_scaled(&self.h, &m, self.hp_p);
                    assert!(sm != 0, "hp bisection hit a root");
                    if sm == self.s_l {
                        self.hp_a = m;
                    } else {
                        self.hp_b = m;
                    }
                }
            }
        }
        self.hp_pows = None;
    }

    /// (scale P, [(lo_j, hi_j)] for j < d) with rho^j in [lo_j, hi_j] / 2^P, from the high-precision enclosure
    pub fn hp_pows(&mut self) -> (u64, &Vec<(Z, Z)>) {
        let p = self.hp_p;
        if self.hp_pows.as_ref().map(|x| x.0) != Some(p) {
            let mut v = Vec::with_capacity(self.d);
            let mut al = Z::one() << p;
            let mut bl = Z::one() << p;
            for j in 0..self.d {
                if j == 0 {
                    v.push((al.clone(), bl.clone()));
                } else {
                    // (a/2^p)^j: multiply previous (scale p) by a, floor/ceil back to scale p
                    al = (&al * &self.hp_a) >> p;
                    let t = &bl * &self.hp_b;
                    bl = -((-t) >> p);
                    v.push((al.clone(), bl.clone()));
                }
            }
            self.hp_pows = Some((p, v));
        }
        let hp = self.hp_pows.as_ref().unwrap();
        (hp.0, &hp.1)
    }

    pub fn refine(&mut self) {
        let _t = crate::prof::timer("refine");
        let m = &self.l + &self.hh;
        self.k += 1;
        self.l <<= 1u32;
        self.hh <<= 1u32;
        self.cur = None;
        self.stats.refines += 1;
        // sign of h at the midpoint m / 2^k: s_l iff m < rho (h changes sign only at rho in the isolating interval);
        // decided by the high-precision enclosure of rho when it is fine enough, else by exact evaluation
        let mut s = 0;
        if self.hp_p >= self.k {
            let ms = &m << (self.hp_p - self.k);
            if ms <= self.hp_a {
                s = self.s_l;
            } else if ms >= self.hp_b {
                s = -self.s_l;
            }
        }
        if s == 0 {
            s = self.sgn_at_h(&m);
        }
        assert!(s != 0, "Rho.refine hit a root");
        if s == self.s_l {
            self.l = m;
        } else {
            self.hh = m;
        }
        if self.k == self.next_snap {
            self.snaps.push(Pows::new(self.k, &self.l, &self.hh, self.d));
            self.next_snap *= 2;
        }
    }

    pub fn refine_to(&mut self, bits: u64) {
        while ((&self.hh - &self.l) << bits) > (Z::one() << self.k) {
            self.refine();
        }
    }

    pub fn lo(&self) -> Q {
        Q::new(self.l.clone(), Z::one() << self.k)
    }
    pub fn hi(&self) -> Q {
        Q::new(self.hh.clone(), Z::one() << self.k)
    }

    fn cur(&mut self) -> &Pows {
        if self.cur.as_ref().map(|c| c.k) != Some(self.k) {
            self.cur = Some(Pows::new(self.k, &self.l, &self.hh, self.d));
        }
        self.cur.as_ref().unwrap()
    }

    /// (lo, hi, den_exp): p(rho) in [lo, hi] / 2^den_exp, at the current level (p reduced)
    fn bounds_raw(&mut self, p: &[Z]) -> (Z, Z, u64) {
        if p.is_empty() {
            return (Z::zero(), Z::zero(), 0);
        }
        let de = self.k * (self.d as u64 - 1);
        let c = self.cur();
        (c.lo(p), c.hi(p), de)
    }

    /// rational interval containing p(rho)
    pub fn bounds(&mut self, p: &[Z]) -> (Q, Q) {
        let p = self.reduce(p);
        let (lo, hi, de) = self.bounds_raw(&p);
        (Q::new(lo, Z::one() << de), Q::new(hi, Z::one() << de))
    }

    pub fn reduce(&self, p: &[Z]) -> Poly {
        pmod_monic(p, &self.h)
    }

    pub fn is_zero(&mut self, p: &[Z]) -> bool {
        self.stats.zero_tests += 1;
        let p = self.reduce(p);
        if p.is_empty() {
            return true;
        }
        let g = qgcd(&to_q(&p), &to_q(&self.h));
        if g.len() <= 1 {
            return false;
        }
        let gi = to_int_poly(&g);
        self.sgn_at(&gi, &self.l) * self.sgn_at(&gi, &self.hh) < 0
    }

    /// exact sign of p(rho) for an arbitrary (unreduced) integer polynomial p
    pub fn sign(&mut self, p: &[Z]) -> i32 {
        let p = self.reduce(p);
        self.sign_reduced(&p)
    }

    /// exact sign of p(rho), p already reduced mod h
    pub fn sign_reduced(&mut self, p: &[Z]) -> i32 {
        if p.is_empty() {
            return 0;
        }
        self.stats.sign_calls += 1;
        // coarse levels first (state-neutral, see the module comment)
        for s in self.snaps.iter() {
            if s.k >= self.k {
                break;
            }
            let r = s.decide(p);
            if r != 0 {
                self.stats.snap_hits += 1;
                return r;
            }
        }
        for _ in 0..TRY {
            let r = self.cur().decide(p);
            if r != 0 {
                return r;
            }
            self.refine();
        }
        if self.is_zero(p) {
            return 0;
        }
        loop {
            let r = self.cur().decide(p);
            if r != 0 {
                return r;
            }
            self.refine();
        }
    }

    /// a positive lower bound for |p(rho)| (p(rho) must be nonzero), tight within a factor 9/8
    pub fn abs_lo(&mut self, p: &[Z]) -> Q {
        let (num, de) = self.abs_lo_raw(p);
        Q::new(num, Z::one() << de)
    }

    /// abs_lo as (numerator, e): the value is numerator / 2^e
    pub fn abs_lo_raw(&mut self, p: &[Z]) -> (Z, u64) {
        let p = self.reduce(p);
        assert!(self.sign_reduced(&p) != 0, "abs_lo of zero");
        loop {
            let (lo, hi, de) = self.bounds_raw(&p);
            let w8 = (&hi - &lo) * 8u32;
            if is_pos(&lo) && w8 <= lo {
                return (lo, de);
            }
            if is_neg(&hi) && w8 <= -&hi {
                return (-hi, de);
            }
            self.refine();
        }
    }

    pub fn abs_hi(&mut self, p: &[Z]) -> Q {
        let (num, de) = self.abs_hi_raw(p);
        Q::new(num, Z::one() << de)
    }

    /// abs_hi as (numerator, e)
    pub fn abs_hi_raw(&mut self, p: &[Z]) -> (Z, u64) {
        let p = self.reduce(p);
        let (lo, hi, de) = self.bounds_raw(&p);
        use num_traits::Signed;
        let a = lo.abs();
        let b = hi.abs();
        (if a >= b { a } else { b }, de)
    }
}
