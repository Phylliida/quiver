//! Fast exact sign engine for the height descent.
//!
//! The descent asks for the signs of small integer combinations of the heights h_i = H_i(rho), where the H_i are
//! integer polynomials whose coefficients can have thousands of bits. The reference decides each sign by interval
//! evaluation of the polynomial at the current isolating interval of rho, refining the interval until the enclosure
//! decides; the level reached matters later, so it must be reproduced exactly.
//!
//! For a polynomial p with p(rho) != 0, the canonical sign computation starting at level k ends at the first level
//! k' >= k at which the canonical enclosure [lo, hi] decides (the enclosure shrinks monotonically). With
//! x_L, x_H the interval ends at that level,
//!     lo = p(rho) - E_L,  E_L = sum_{c_j>0} c_j (rho^j - x_L^j) + sum_{c_j<0} |c_j| (x_H^j - rho^j) >= 0,
//!     hi = p(rho) + E_H,  E_H = sum_{c_j>0} c_j (x_H^j - rho^j) + sum_{c_j<0} |c_j| (rho^j - x_L^j) >= 0,
//! so for p(rho) > 0 the enclosure decides iff p(rho) > E_L, and for p(rho) < 0 iff |p(rho)| > E_H.
//! This module decides these comparisons with rigorous approximations (floating intervals with directed rounding,
//! then fixed-point big-integer intervals), and falls back to the exact canonical evaluation whenever a comparison is
//! too close to call, and to the reference `sign_reduced` whenever the sign of p(rho) itself cannot be separated from
//! zero (this also covers p(rho) = 0 exactly). Therefore every sign and every refinement is exactly the reference's.

use crate::arith::*;
use crate::rho::Rho;
use num_integer::Integer;
use num_traits::{Signed, Zero};
use std::cmp::Ordering;

// =====================================================================================================================
// software "floating" intervals with directed rounding: value m 2^e with integers m, e, |m| in [2^61, 2^62] (or m = 0).
// No hardware floating point is involved; every operation rounds outward, so enclosures are rigorous.
// =====================================================================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct F {
    pub m: i64,
    pub e: i64,
}

const FZERO: F = F { m: 0, e: 0 };

fn fnorm(m: i128, e: i64, up: bool) -> F {
    if m == 0 {
        return FZERO;
    }
    let bits = 128 - m.unsigned_abs().leading_zeros() as i64;
    if bits > 62 {
        let s = (bits - 62) as u32;
        let mm = if up { -((-m) >> s) } else { m >> s };
        F { m: mm as i64, e: e + s as i64 }
    } else {
        let s = (62 - bits) as u32;
        F { m: (m << s) as i64, e: e - s as i64 }
    }
}

impl F {
    /// z 2^sc rounded down (up = false) or up
    pub fn from_z(z: &Z, sc: i64, up: bool) -> F {
        if z.is_zero() {
            return FZERO;
        }
        let b = z.bits();
        if b <= 120 {
            let m: i128 = i128::try_from(z).unwrap();
            return fnorm(m, sc, up);
        }
        // top two 64-bit digits (allocation free): |z| = x 2^s + rest, 0 <= rest < 2^s
        let nd = z.iter_u64_digits().len();
        let mut it = z.iter_u64_digits().rev();
        let hi = it.next().unwrap() as u128;
        let lo = it.next().unwrap() as u128;
        let mag: u128 = (hi << 64) | lo;
        let s = 64 * (nd as u64 - 2);
        let mag = (mag >> 1) as i128; // keep below 2^127
        let s = s + 1;
        let m: i128 = if is_pos(z) {
            if up {
                mag + 1
            } else {
                mag
            }
        } else if up {
            -mag
        } else {
            -mag - 1
        };
        fnorm(m, sc + s as i64, up)
    }
    /// n / d (d > 0) rounded down or up
    pub fn from_q(n: &Z, d: &Z, up: bool) -> F {
        if n.is_zero() {
            return FZERO;
        }
        // q = floor or ceil of n 2^s / d with about 120 bits
        let s: i64 = 121 + d.bits() as i64 - n.bits() as i64;
        let (num, den) = if s >= 0 { (n << (s as u64), d.clone()) } else { (n.clone(), d << ((-s) as u64)) };
        let q = num.div_floor(&den);
        let q = if up && !(&q * &den == num) { q + 1 } else { q };
        F::from_z(&q, -s, up)
    }
    pub fn one() -> F {
        F { m: 1 << 61, e: -61 }
    }
    /// a / b for b > 0, rounded down or up
    pub fn div(a: F, b: F, up: bool) -> F {
        assert!(b.m > 0);
        if a.m == 0 {
            return FZERO;
        }
        let num = (a.m as i128) << 64;
        let den = b.m as i128;
        let q = num.div_euclid(den);
        let q = if up && q * den != num { q + 1 } else { q };
        fnorm(q, a.e - b.e - 64, up)
    }
    pub fn neg(self) -> F {
        F { m: -self.m, e: self.e }
    }
    pub fn sign(self) -> i32 {
        self.m.signum() as i32
    }
    pub fn add(a: F, b: F, up: bool) -> F {
        if a.m == 0 {
            return b;
        }
        if b.m == 0 {
            return a;
        }
        let (x, y) = if a.e >= b.e { (a, b) } else { (b, a) };
        let d = x.e - y.e;
        if d <= 62 {
            fnorm(((x.m as i128) << d) + y.m as i128, y.e, up)
        } else if up {
            if y.m > 0 {
                fnorm(x.m as i128 + 1, x.e, true)
            } else {
                x
            }
        } else if y.m < 0 {
            fnorm(x.m as i128 - 1, x.e, false)
        } else {
            x
        }
    }
    pub fn mul(a: F, b: F, up: bool) -> F {
        fnorm(a.m as i128 * b.m as i128, a.e + b.e, up)
    }
    pub fn cmp(a: F, b: F) -> Ordering {
        let (sa, sb) = (a.m.signum(), b.m.signum());
        if sa != sb {
            return sa.cmp(&sb);
        }
        if sa == 0 {
            return Ordering::Equal;
        }
        // same nonzero sign; normalized mantissas
        let (x, y, flip) = if a.e >= b.e { (a, b, false) } else { (b, a, true) };
        let d = x.e - y.e;
        let o = if d > 62 {
            // |x| >= 2^61 2^x.e > 2^62 2^y.e >= |y|
            if x.m > 0 {
                Ordering::Greater
            } else {
                Ordering::Less
            }
        } else {
            (((x.m as i128) << d)).cmp(&(y.m as i128))
        };
        if flip {
            o.reverse()
        } else {
            o
        }
    }
    pub fn max(a: F, b: F) -> F {
        if F::cmp(a, b) == Ordering::Less {
            b
        } else {
            a
        }
    }
    pub fn gt(a: F, b: F) -> bool {
        F::cmp(a, b) == Ordering::Greater
    }
    pub fn le(a: F, b: F) -> bool {
        F::cmp(a, b) != Ordering::Greater
    }
}

/// closed interval [lo, hi]
#[derive(Clone, Copy, Debug)]
pub struct Iv {
    pub lo: F,
    pub hi: F,
}

impl Iv {
    pub fn zero() -> Iv {
        Iv { lo: FZERO, hi: FZERO }
    }
    /// [lo, hi] / 2^f for integers lo <= hi
    pub fn from_fx(lo: &Z, hi: &Z, f: u64) -> Iv {
        Iv { lo: F::from_z(lo, -(f as i64), false), hi: F::from_z(hi, -(f as i64), true) }
    }
    pub fn from_z(z: &Z) -> Iv {
        Iv { lo: F::from_z(z, 0, false), hi: F::from_z(z, 0, true) }
    }
    pub fn from_i(c: i64) -> Iv {
        let f = fnorm(c as i128, 0, false);
        Iv { lo: f, hi: f }
    }
    /// n / d, d > 0
    pub fn from_q(n: &Z, d: &Z) -> Iv {
        Iv { lo: F::from_q(n, d, false), hi: F::from_q(n, d, true) }
    }
    pub fn add(a: Iv, b: Iv) -> Iv {
        Iv { lo: F::add(a.lo, b.lo, false), hi: F::add(a.hi, b.hi, true) }
    }
    pub fn mul(a: Iv, b: Iv) -> Iv {
        // sign-definite cases need only two products
        let (ap, an) = (a.lo.m >= 0, a.hi.m <= 0);
        let (bp, bn) = (b.lo.m >= 0, b.hi.m <= 0);
        if ap && bp {
            return Iv { lo: F::mul(a.lo, b.lo, false), hi: F::mul(a.hi, b.hi, true) };
        }
        if an && bn {
            return Iv { lo: F::mul(a.hi, b.hi, false), hi: F::mul(a.lo, b.lo, true) };
        }
        if ap && bn {
            return Iv { lo: F::mul(a.hi, b.lo, false), hi: F::mul(a.lo, b.hi, true) };
        }
        if an && bp {
            return Iv { lo: F::mul(a.lo, b.hi, false), hi: F::mul(a.hi, b.lo, true) };
        }
        let c = [(a.lo, b.lo), (a.lo, b.hi), (a.hi, b.lo), (a.hi, b.hi)];
        let mut lo = F::mul(c[0].0, c[0].1, false);
        let mut hi = F::mul(c[0].0, c[0].1, true);
        for &(x, y) in &c[1..] {
            let l = F::mul(x, y, false);
            let h = F::mul(x, y, true);
            if F::cmp(l, lo) == Ordering::Less {
                lo = l;
            }
            if F::cmp(h, hi) == Ordering::Greater {
                hi = h;
            }
        }
        Iv { lo, hi }
    }
    /// a / b for intervals with b > 0
    pub fn div_pos(a: Iv, b: Iv) -> Iv {
        assert!(b.lo.m > 0);
        let lo = if a.lo.m >= 0 { F::div(a.lo, b.hi, false) } else { F::div(a.lo, b.lo, false) };
        let hi = if a.hi.m >= 0 { F::div(a.hi, b.lo, true) } else { F::div(a.hi, b.hi, true) };
        Iv { lo, hi }
    }
    /// enclosure of max(x, y) for x in a, y in b
    pub fn max(a: Iv, b: Iv) -> Iv {
        Iv { lo: F::max(a.lo, b.lo), hi: F::max(a.hi, b.hi) }
    }
    /// +1 / -1 if the interval excludes 0, else 0
    pub fn sign(self) -> i32 {
        if self.lo.m > 0 {
            1
        } else if self.hi.m < 0 {
            -1
        } else {
            0
        }
    }
    /// interval of |v| (assumes the sign is known: s != 0)
    pub fn abs_with(self, s: i32) -> Iv {
        if s > 0 {
            self
        } else {
            Iv { lo: self.hi.neg(), hi: self.lo.neg() }
        }
    }
}

// =====================================================================================================================
// the engine
// =====================================================================================================================

/// deltas at one level k: rho^j - x_L^j and x_H^j - rho^j (j < d) as intervals, and upper bounds of their max
struct Deltas {
    k: u64,
    dl: Vec<Iv>,
    dh: Vec<Iv>,
    dmax: Vec<F>,
}

pub struct Engine {
    n: usize,
    d: usize,
    /// scale p, midpoints M_j and radii r_j of rho^j (|rho^j 2^p - M_j| <= r_j, r_j given as absolute F bounds)
    p: u64,
    mj: Vec<Z>,
    rj: Vec<F>,
    /// exact centers S_i = sum_j c_ij M_j (so h_i 2^p is within sum_j |c_ij| r_j 2^p of S_i), absolute radii
    s: Vec<Z>,
    rad: Vec<F>,
    /// floating enclosures of h_i
    fv: Vec<Iv>,
    /// upper bounds of |coefficient j of H_i|, and enclosures of the coefficients
    cm: Vec<Vec<F>>,
    cf: Vec<Vec<Iv>>,
    deltas: Option<Deltas>,
    /// per H_i: upper bound of sum_j |c_ij| max(delta_L_j, delta_H_j) at level eup_k
    eup: Vec<F>,
    eup_k: u64,
    check: bool,
    pub stats: [u64; 14],
}

/// absolute precision (bits) the decisions at level k need from the enclosures
fn need(k: u64) -> u64 {
    k + 64
}

/// 2^-e as an F value
fn pow2neg(e: u64) -> F {
    F { m: 1 << 61, e: -(e as i64) - 61 }
}

/// a term list: sum alpha_t h_{i_t}
/// one term c z h_i (z = None means 1) with zf an enclosure of z (or of 1)
#[derive(Clone, Copy)]
pub struct T<'a> {
    pub c: i64,
    pub z: Option<&'a Z>,
    pub zf: Iv,
    pub i: usize,
}

impl<'a> T<'a> {
    pub fn int(c: i64, i: usize) -> T<'a> {
        T { c, z: None, zf: Iv::from_i(1), i }
    }
    pub fn big(c: i64, z: &'a Z, zf: Iv, i: usize) -> T<'a> {
        T { c, z: Some(z), zf, i }
    }
    pub fn coef(&self) -> Z {
        match self.z {
            None => Z::from(self.c),
            Some(z) => z * self.c,
        }
    }
    fn coef_iv(&self) -> Iv {
        Iv::mul(self.zf, Iv::from_i(self.c))
    }
    pub fn neg(&self) -> T<'a> {
        T { c: -self.c, ..*self }
    }
}

pub type Terms<'a> = [T<'a>];

pub fn exact_poly(terms: &Terms, hs: &[Poly]) -> Poly {
    let mut r: Vec<Z> = vec![];
    for t in terms {
        let a = t.coef();
        let p = &hs[t.i];
        if r.len() < p.len() {
            r.resize(p.len(), Z::zero());
        }
        for (j, c) in p.iter().enumerate() {
            r[j] += &a * c;
        }
    }
    ptrim(r)
}

impl Engine {
    pub fn new(r: &mut Rho, hs: &[Poly]) -> Engine {
        let n = hs.len();
        let mut e = Engine {
            n,
            d: r.d,
            p: 0,
            mj: vec![],
            rj: vec![],
            s: vec![Z::zero(); n],
            rad: vec![FZERO; n],
            fv: vec![Iv::zero(); n],
            cm: vec![vec![]; n],
            cf: vec![vec![]; n],
            deltas: None,
            eup: vec![FZERO; n],
            eup_k: u64::MAX,
            check: std::env::var("MA_CHECK").map(|v| v == "1").unwrap_or(false),
            stats: [0; 14],
        };
        for i in 0..n {
            e.set_cm(hs, i);
        }
        e.rescale(r, hs);
        e
    }

    fn set_cm(&mut self, hs: &[Poly], i: usize) {
        self.cf[i] = (0..self.d).map(|j| hs[i].get(j).map_or(Iv::zero(), |c| Iv::from_z(c))).collect();
        self.cm[i] = self.cf[i].iter().map(|v| F::max(v.hi, v.lo.neg())).collect();
    }

    fn set_rad(&mut self, i: usize) {
        let mut r = FZERO;
        for j in 0..self.d {
            r = F::add(r, F::mul(self.cm[i][j], self.rj[j], true), true);
        }
        self.rad[i] = r;
        let p = -(self.p as i64);
        self.fv[i] = Iv {
            lo: F::add(F::from_z(&self.s[i], p, false), r.neg(), false),
            hi: F::add(F::from_z(&self.s[i], p, true), r, true),
        };
    }

    /// choose the scale from the current level and coefficient sizes; recompute M_j, r_j and all centers
    fn rescale(&mut self, r: &mut Rho, hs: &[Poly]) {
        let _t = crate::prof::timer("eng_rescale");
        self.stats[0] += 1;
        let cb = hs.iter().map(|h| max_abs_bits(h)).max().unwrap_or(0);
        let base = cb + need(r.k) + 64;
        let p = base + base / 4 + 512;
        r.hp_ensure(p + 8);
        let (hp, pw) = r.hp_pows();
        let sh = hp - p;
        let mut mj = Vec::with_capacity(self.d);
        let mut rj = Vec::with_capacity(self.d);
        for j in 0..self.d {
            let lo = &pw[j].0 >> sh;
            let hi = -((-&pw[j].1) >> sh);
            let m = (&lo + &hi) >> 1u32;
            let rr = {
                let a = &m - &lo;
                let b = &hi - &m;
                if a >= b {
                    a
                } else {
                    b
                }
            };
            rj.push(F::from_z(&rr, -(p as i64), true));
            mj.push(m);
        }
        self.p = p;
        self.mj = mj;
        self.rj = rj;
        for i in 0..self.n {
            let mut acc = Z::zero();
            for (j, c) in hs[i].iter().enumerate() {
                if !c.is_zero() {
                    acc += c * &self.mj[j];
                }
            }
            self.s[i] = acc;
            self.set_rad(i);
        }
    }

    /// true when an enclosure is too wide for decisions at level k
    fn stale(&self, k: u64, terms: &Terms) -> bool {
        let lim = pow2neg(need(k) + 16);
        terms.iter().any(|t| F::gt(self.rad[t.i], lim))
    }

    /// after the descent step H_i <- e (H_i - al H_j) (al > 0), with hs already updated
    fn eup_one(&self, i: usize) -> F {
        let dl = self.deltas.as_ref().unwrap();
        let mut e = FZERO;
        for j in 1..self.d {
            e = F::add(e, F::mul(self.cm[i][j], dl.dmax[j], true), true);
        }
        e
    }

    pub fn update(&mut self, r: &mut Rho, hs: &[Poly], i: usize, j: usize, al: &Z, e: i64) {
        let _t = crate::prof::timer("eng_update");
        let v = &self.s[i] - al * &self.s[j];
        self.s[i] = if e < 0 { -v } else { v };
        self.set_cm(hs, i);
        if self.eup_k == r.k && self.deltas.as_ref().map(|d| d.k) == Some(r.k) {
            self.eup[i] = self.eup_one(i);
        } else {
            self.eup_k = u64::MAX;
        }
        self.set_rad(i);
        if F::gt(self.rad[i], pow2neg(need(r.k) + 32)) {
            self.rescale(r, hs);
        }
    }

    fn deltas(&mut self, r: &mut Rho) -> &Deltas {
        let k = r.k;
        if self.deltas.as_ref().map(|d| d.k) != Some(k) {
            let _t = crate::prof::timer("eng_deltas");
            self.stats[1] += 1;
            r.hp_ensure(k + 160);
            let d = self.d;
            let (p, ha, hb) = r.hp();
            // t_L = rho - x_L, t_H = x_H - rho at scale p (x_L = L / 2^k), clamped at 0 (both are > 0)
            let xl = &r.l << (p - k);
            let xh = &r.hh << (p - k);
            let zero = Z::zero();
            let clamp = |x: Z| if is_neg(&x) { zero.clone() } else { x };
            let tl = Iv::from_fx(&clamp(ha - &xl), &clamp(hb - &xl), p);
            let th = Iv::from_fx(&clamp(&xh - hb), &clamp(&xh - ha), p);
            let rho = Iv::from_fx(ha, hb, p);
            let xlv = Iv::from_fx(&r.l, &r.l, k);
            let xhv = Iv::from_fx(&r.hh, &r.hh, k);
            // x^j - y^j = (x - y) sum_{a < j} x^a y^(j-1-a)
            let pows = |x: Iv| -> Vec<Iv> {
                let mut v = vec![Iv::from_z(&Z::from(1))];
                for _ in 1..d {
                    let last = *v.last().unwrap();
                    v.push(Iv::mul(last, x));
                }
                v
            };
            let (pr, pl, ph) = (pows(rho), pows(xlv), pows(xhv));
            let mut dl = Vec::with_capacity(d);
            let mut dh = Vec::with_capacity(d);
            let mut dmax = Vec::with_capacity(d);
            for j in 0..d {
                if j == 0 {
                    dl.push(Iv::zero());
                    dh.push(Iv::zero());
                    dmax.push(FZERO);
                    continue;
                }
                let mut sl = Iv::zero();
                let mut sh = Iv::zero();
                for a in 0..j {
                    sl = Iv::add(sl, Iv::mul(pr[a], pl[j - 1 - a]));
                    sh = Iv::add(sh, Iv::mul(ph[a], pr[j - 1 - a]));
                }
                let mut ivl = Iv::mul(tl, sl);
                let mut ivh = Iv::mul(th, sh);
                if ivl.lo.m < 0 {
                    ivl.lo = FZERO;
                }
                if ivh.lo.m < 0 {
                    ivh.lo = FZERO;
                }
                dmax.push(F::max(ivl.hi, ivh.hi));
                dl.push(ivl);
                dh.push(ivh);
            }
            self.deltas = Some(Deltas { k, dl, dh, dmax });
        }
        self.deltas.as_ref().unwrap()
    }

    fn value_float(&self, terms: &Terms, af: &[Iv]) -> Iv {
        let mut v = Iv::zero();
        for (t, tm) in terms.iter().enumerate() {
            v = Iv::add(v, Iv::mul(af[t], self.fv[tm.i]));
        }
        v
    }

    /// E_L (s > 0) or E_H (s < 0) at the current level from coefficient enclosures cj (an enclosure containing 0
    /// contributes [0, max |c_j| max(delta_L, delta_H)])
    fn e_from_coefs(dl: &Deltas, cj: &[Iv], s: i32) -> (F, F) {
        let mut elo = FZERO;
        let mut ehi = FZERO;
        for j in 1..cj.len() {
            let c = cj[j];
            let sg = c.sign();
            if sg == 0 {
                let cmax = F::max(c.hi, c.lo.neg());
                if cmax.m != 0 {
                    ehi = F::add(ehi, F::mul(cmax, dl.dmax[j], true), true);
                }
                continue;
            }
            let ca = c.abs_with(sg);
            let dj = if (sg > 0) == (s > 0) { dl.dl[j] } else { dl.dh[j] };
            elo = F::add(elo, F::mul(ca.lo, dj.lo, false), false);
            ehi = F::add(ehi, F::mul(ca.hi, dj.hi, true), true);
        }
        (elo, ehi)
    }

    /// enclosure from the exact center sum_t alpha_t S_t and the radius sum_t |alpha_t| rad_t
    fn value_fixed(&mut self, terms: &Terms) -> Iv {
        self.stats[7] += 1;
        let mut c = Z::zero();
        let mut rad = FZERO;
        for t in terms {
            let a = t.coef();
            c += &a * &self.s[t.i];
            let af = t.coef_iv();
            let am = F::max(af.hi, af.lo.neg());
            rad = F::add(rad, F::mul(am, self.rad[t.i], true), true);
        }
        let p = -(self.p as i64);
        Iv { lo: F::add(F::from_z(&c, p, false), rad.neg(), false), hi: F::add(F::from_z(&c, p, true), rad, true) }
    }

    pub fn sign(&mut self, r: &mut Rho, terms: &Terms, hs: &[Poly]) -> i32 {
        let _t = crate::prof::timer("eng_sign");
        if self.check {
            let p = exact_poly(terms, hs);
            let mut rc = r.clone();
            let want = rc.sign_reduced(&p);
            let got = self.sign_inner(r, terms, hs);
            assert!(want == got && rc.k == r.k, "fast sign mismatch: want {} got {} (k {} vs {})", want, got, rc.k, r.k);
            return got;
        }
        self.sign_inner(r, terms, hs)
    }

    fn sign_inner(&mut self, r: &mut Rho, terms: &Terms, hs: &[Poly]) -> i32 {
        r.stats.sign_calls += 1;
        let mut exact: Option<Poly> = None;
        let nt = terms.len();
        assert!(nt <= 8);
        let mut af = [Iv::zero(); 8];
        let mut am = [FZERO; 8];
        for (t, tm) in terms.iter().enumerate() {
            af[t] = tm.coef_iv();
            am[t] = F::max(af[t].hi, af[t].lo.neg());
        }
        let af = &af[..nt];
        let mut cj_float: Option<Vec<Iv>> = None;
        // 1. sign of the value
        let mut tier = 1;
        let mut v = self.value_float(terms, af);
        if v.sign() == 0 {
            tier = 2;
            v = self.value_fixed(terms);
            if v.sign() == 0 {
                // fresh enclosures at a finer scale, then give up to the reference
                if self.stale(r.k, terms) {
                    self.rescale(r, hs);
                    v = self.value_fixed(terms);
                }
                if v.sign() == 0 {
                    self.stats[2] += 1;
                    let p = exact_poly(terms, hs);
                    return r.sign_reduced(&p);
                }
            }
        }
        let s = v.sign();
        // 2. level loop: decided at the current level, or refine
        loop {
            let av = v.abs_with(s);
            // quick upper bound of E from coefficient magnitudes
            let eup = {
                self.deltas(r);
                if self.eup_k != r.k {
                    for i in 0..self.n {
                        self.eup[i] = self.eup_one(i);
                    }
                    self.eup_k = r.k;
                }
                let mut e = FZERO;
                for (t, tm) in terms.iter().enumerate() {
                    e = F::add(e, F::mul(am[t], self.eup[tm.i], true), true);
                }
                e
            };
            if F::gt(av.lo, eup) {
                self.stats[3] += 1;
                return s;
            }
            if exact.is_none() {
                // coefficient enclosures from floating arithmetic (exact quality unless coefficients cancel)
                if cj_float.is_none() {
                    let mut cj = vec![Iv::zero(); self.d];
                    for j in 1..self.d {
                        let mut c = Iv::zero();
                        for (t, tm) in terms.iter().enumerate() {
                            c = Iv::add(c, Iv::mul(af[t], self.cf[tm.i][j]));
                        }
                        cj[j] = c;
                    }
                    cj_float = Some(cj);
                }
                let (elo, ehi) = Engine::e_from_coefs(self.deltas.as_ref().unwrap(), cj_float.as_ref().unwrap(), s);
                if F::gt(av.lo, ehi) {
                    self.stats[11] += 1;
                    return s;
                }
                if F::le(av.hi, elo) {
                    self.stats[5] += 1;
                    r.refine();
                    continue;
                }
            }
            if exact.is_none() {
                self.stats[8] += 1;
                self.stats[9] += terms.iter().map(|t| t.z.map_or(0, |z| z.bits())).max().unwrap_or(0);
                let _t = crate::prof::timer("eng_exact_poly");
                exact = Some(exact_poly(terms, hs));
            }
            let p = exact.as_ref().unwrap();
            let (elo, ehi) = {
                let dl = self.deltas(r);
                let mut elo = FZERO;
                let mut ehi = FZERO;
                for (j, c) in p.iter().enumerate() {
                    if j == 0 || c.is_zero() {
                        continue;
                    }
                    // E_L uses dl for c > 0 and dh for c < 0; E_H the other way round
                    let use_l = (is_pos(c)) == (s > 0);
                    let dj = if use_l { dl.dl[j] } else { dl.dh[j] };
                    let ca = c.abs();
                    let clo = F::from_z(&ca, 0, false);
                    let chi = F::from_z(&ca, 0, true);
                    elo = F::add(elo, F::mul(clo, dj.lo, false), false);
                    ehi = F::add(ehi, F::mul(chi, dj.hi, true), true);
                }
                (elo, ehi)
            };
            if F::gt(av.lo, ehi) {
                self.stats[4] += 1;
                return s;
            }
            if F::le(av.hi, elo) {
                // not decided at this level: the reference refines
                self.stats[5] += 1;
                r.refine();
                continue;
            }
            // too close to call with these enclosures
            if tier == 1 {
                tier = 2;
                v = self.value_fixed(terms);
                continue;
            }
            if tier == 2 && self.stale(r.k, terms) {
                tier = 3;
                self.rescale(r, hs);
                v = self.value_fixed(terms);
                if v.sign() != s {
                    // cannot happen (enclosures are rigorous); be safe
                    let p = exact_poly(terms, hs);
                    return r.sign_reduced(&p);
                }
                continue;
            }
            // exact canonical decision at this level
            self.stats[6] += 1;
            let dec = r.decide_current(p);
            if dec != 0 {
                assert!(dec == s, "fast sign: enclosure disagrees with the exact sign");
                return s;
            }
            r.refine();
        }
    }
}
