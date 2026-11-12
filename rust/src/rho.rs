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
        let mut r = Rho { h, d, k, l, hh, s_l: 0, cur: None, snaps: vec![], next_snap, stats: RhoStats::default() };
        r.s_l = r.sgn_at_h(&r.l.clone());
        assert!(r.s_l != 0 && r.sgn_at_h(&r.hh.clone()) == -r.s_l, "Rho: not an isolating interval");
        r
    }

    /// sign of p(X/2^k) (numerator over 2^(k deg p))
    pub fn sgn_at(&self, p: &[Z], x: &Z) -> i32 {
        if p.is_empty() {
            return 0;
        }
        let e = p.len() - 1;
        // Horner: acc = p_e; acc = acc X + p_i 2^(k (e - i))
        let mut acc = p[e].clone();
        for i in (0..e).rev() {
            acc *= x;
            if !p[i].is_zero() {
                acc += &p[i] << (self.k * (e - i) as u64);
            }
        }
        sgn(&acc)
    }

    fn sgn_at_h(&self, x: &Z) -> i32 {
        let h = self.h.clone();
        self.sgn_at(&h, x)
    }

    pub fn refine(&mut self) {
        let m = &self.l + &self.hh;
        self.k += 1;
        self.l <<= 1u32;
        self.hh <<= 1u32;
        self.cur = None;
        self.stats.refines += 1;
        let s = self.sgn_at_h(&m);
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
        let p = self.reduce(p);
        assert!(self.sign_reduced(&p) != 0, "abs_lo of zero");
        loop {
            let (lo, hi, de) = self.bounds_raw(&p);
            let w8 = (&hi - &lo) * 8u32;
            if is_pos(&lo) && w8 <= lo {
                return Q::new(lo, Z::one() << de);
            }
            if is_neg(&hi) && w8 <= -&hi {
                return Q::new(-hi, Z::one() << de);
            }
            self.refine();
        }
    }

    pub fn abs_hi(&mut self, p: &[Z]) -> Q {
        let p = self.reduce(p);
        let (lo, hi, de) = self.bounds_raw(&p);
        use num_traits::Signed;
        let a = lo.abs();
        let b = hi.abs();
        Q::new(if a >= b { a } else { b }, Z::one() << de)
    }
}
