//! Exact arithmetic: big integers, rationals, integer and rational polynomials, integer matrices.
//! There is no floating point anywhere in this crate's decision logic.

use num_bigint::{BigInt, Sign};
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use std::cmp::Ordering;

pub type Z = BigInt;
/// integer polynomial, coefficients lowest degree first, trimmed (no trailing zeros; the zero polynomial is empty)
pub type Poly = Vec<Z>;
pub type Mat = Vec<Vec<Z>>;

#[inline]
pub fn z(x: i64) -> Z {
    Z::from(x)
}

#[inline]
pub fn sgn(x: &Z) -> i32 {
    match x.sign() {
        Sign::Minus => -1,
        Sign::NoSign => 0,
        Sign::Plus => 1,
    }
}

#[inline]
pub fn is_pos(x: &Z) -> bool {
    x.sign() == Sign::Plus
}
#[inline]
pub fn is_neg(x: &Z) -> bool {
    x.sign() == Sign::Minus
}

pub fn factorial(n: usize) -> Z {
    let mut r = Z::one();
    for i in 2..=n {
        r *= i as u64;
    }
    r
}

/// floor(sqrt(x)) for x >= 0
pub fn isqrt(x: &Z) -> Z {
    use num_integer::Roots;
    assert!(!is_neg(x));
    x.sqrt()
}

/// smallest integer r >= 0 with r^p >= x
pub fn iroot_ceil(x: &Z, p: u32) -> Z {
    if *x <= Z::one() {
        return if is_pos(x) { x.clone() } else { Z::zero() };
    }
    use num_integer::Roots;
    let mut r = x.nth_root(p); // floor
    while num_traits::pow(r.clone(), p as usize) < *x {
        r += 1;
    }
    r
}

// =====================================================================================================================
// rationals
// =====================================================================================================================

/// rational number n/d with d > 0 (normalized when built with `Q::new`; value semantics for comparisons)
#[derive(Clone, Debug)]
pub struct Q {
    pub n: Z,
    pub d: Z,
}

impl Q {
    pub fn new(n: Z, d: Z) -> Q {
        assert!(!d.is_zero(), "division by zero");
        let (n, d) = if is_neg(&d) { (-n, -d) } else { (n, d) };
        if n.is_zero() {
            return Q { n, d: Z::one() };
        }
        // fast path: a power of two on either side (num-bigint's binary gcd takes O(bits) passes there)
        let tzd = d.trailing_zeros().unwrap_or(0);
        if d.bits() == tzd + 1 {
            let s = tzd.min(n.trailing_zeros().unwrap_or(0));
            return if s == 0 { Q { n, d } } else { Q { n: n >> s, d: d >> s } };
        }
        let tzn = n.trailing_zeros().unwrap_or(0);
        if n.bits() == tzn + 1 {
            let s = tzn.min(tzd);
            return if s == 0 { Q { n, d } } else { Q { n: n >> s, d: d >> s } };
        }
        let g = n.gcd(&d);
        if g.is_one() {
            Q { n, d }
        } else {
            Q { n: n / &g, d: d / &g }
        }
    }
    /// unnormalized (d > 0 required)
    pub fn raw(n: Z, d: Z) -> Q {
        debug_assert!(is_pos(&d));
        Q { n, d }
    }
    pub fn int(n: Z) -> Q {
        Q { n, d: Z::one() }
    }
    pub fn from_i(n: i64) -> Q {
        Q::int(z(n))
    }
    pub fn zero() -> Q {
        Q::from_i(0)
    }
    pub fn one() -> Q {
        Q::from_i(1)
    }
    pub fn is_zero(&self) -> bool {
        self.n.is_zero()
    }
    pub fn sign(&self) -> i32 {
        sgn(&self.n)
    }
    pub fn add(&self, o: &Q) -> Q {
        if self.d == o.d {
            Q::new(&self.n + &o.n, self.d.clone())
        } else {
            Q::new(&self.n * &o.d + &o.n * &self.d, &self.d * &o.d)
        }
    }
    pub fn sub(&self, o: &Q) -> Q {
        if self.d == o.d {
            Q::new(&self.n - &o.n, self.d.clone())
        } else {
            Q::new(&self.n * &o.d - &o.n * &self.d, &self.d * &o.d)
        }
    }
    pub fn mul(&self, o: &Q) -> Q {
        Q::new(&self.n * &o.n, &self.d * &o.d)
    }
    pub fn div(&self, o: &Q) -> Q {
        Q::new(&self.n * &o.d, &self.d * &o.n)
    }
    /// unnormalized product (value-correct)
    pub fn rmul(&self, o: &Q) -> Q {
        Q::raw(&self.n * &o.n, &self.d * &o.d)
    }
    /// unnormalized quotient (value-correct)
    pub fn rdiv(&self, o: &Q) -> Q {
        if is_neg(&o.n) {
            Q::raw(-(&self.n * &o.d), &self.d * (-&o.n))
        } else {
            Q::raw(&self.n * &o.d, &self.d * &o.n)
        }
    }
    /// unnormalized sum
    pub fn radd(&self, o: &Q) -> Q {
        if self.d == o.d {
            Q::raw(&self.n + &o.n, self.d.clone())
        } else {
            Q::raw(&self.n * &o.d + &o.n * &self.d, &self.d * &o.d)
        }
    }
    pub fn neg(&self) -> Q {
        Q { n: -&self.n, d: self.d.clone() }
    }
    pub fn abs(&self) -> Q {
        if is_neg(&self.n) {
            self.neg()
        } else {
            self.clone()
        }
    }
    pub fn pow(&self, e: u32) -> Q {
        Q { n: num_traits::pow(self.n.clone(), e as usize), d: num_traits::pow(self.d.clone(), e as usize) }
    }
    pub fn floor(&self) -> Z {
        self.n.div_floor(&self.d)
    }
    pub fn ceil(&self) -> Z {
        -((-&self.n).div_floor(&self.d))
    }
    pub fn normalized(&self) -> Q {
        Q::new(self.n.clone(), self.d.clone())
    }
    /// Python max(a, b): the first maximal element
    pub fn max_of(a: Q, b: Q) -> Q {
        if b > a {
            b
        } else {
            a
        }
    }
    pub fn min_of(a: Q, b: Q) -> Q {
        if b < a {
            b
        } else {
            a
        }
    }
    /// str(Fraction): "n" or "n/d" (normalized)
    pub fn to_string_py(&self) -> String {
        let q = self.normalized();
        if q.d.is_one() {
            q.n.to_string()
        } else {
            format!("{}/{}", q.n, q.d)
        }
    }
}

impl PartialEq for Q {
    fn eq(&self, o: &Q) -> bool {
        &self.n * &o.d == &o.n * &self.d
    }
}
impl Eq for Q {}
impl PartialOrd for Q {
    fn partial_cmp(&self, o: &Q) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}
impl Ord for Q {
    fn cmp(&self, o: &Q) -> Ordering {
        if self.d == o.d {
            self.n.cmp(&o.n)
        } else {
            (&self.n * &o.d).cmp(&(&o.n * &self.d))
        }
    }
}

// =====================================================================================================================
// integer polynomials
// =====================================================================================================================

pub fn ptrim(mut p: Poly) -> Poly {
    while let Some(x) = p.last() {
        if x.is_zero() {
            p.pop();
        } else {
            break;
        }
    }
    p
}

pub fn padd(a: &[Z], b: &[Z]) -> Poly {
    let n = a.len().max(b.len());
    let mut r = Vec::with_capacity(n);
    for i in 0..n {
        r.push(match (a.get(i), b.get(i)) {
            (Some(x), Some(y)) => x + y,
            (Some(x), None) => x.clone(),
            (None, Some(y)) => y.clone(),
            _ => unreachable!(),
        });
    }
    ptrim(r)
}

pub fn psub(a: &[Z], b: &[Z]) -> Poly {
    let n = a.len().max(b.len());
    let mut r = Vec::with_capacity(n);
    for i in 0..n {
        r.push(match (a.get(i), b.get(i)) {
            (Some(x), Some(y)) => x - y,
            (Some(x), None) => x.clone(),
            (None, Some(y)) => -y,
            _ => unreachable!(),
        });
    }
    ptrim(r)
}

pub fn pscale(a: &[Z], k: &Z) -> Poly {
    if k.is_zero() {
        return vec![];
    }
    ptrim(a.iter().map(|x| x * k).collect())
}

pub fn pneg(a: &[Z]) -> Poly {
    a.iter().map(|x| -x).collect()
}

pub fn pmul(a: &[Z], b: &[Z]) -> Poly {
    if a.is_empty() || b.is_empty() {
        return vec![];
    }
    let mut r = vec![Z::zero(); a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() {
        if !x.is_zero() {
            for (j, y) in b.iter().enumerate() {
                r[i + j] += x * y;
            }
        }
    }
    ptrim(r)
}

pub fn pderiv(a: &[Z]) -> Poly {
    ptrim((1..a.len()).map(|i| &a[i] * (i as u64)).collect())
}

/// quotient and remainder of the integer polynomial a by the monic integer polynomial h
pub fn pdivmod_monic(a: &[Z], h: &[Z]) -> (Poly, Poly) {
    let mut a: Vec<Z> = a.to_vec();
    let d = h.len() - 1;
    let mut q = vec![Z::zero(); a.len().saturating_sub(d)];
    if a.len() > d {
        for i in (d..a.len()).rev() {
            if !a[i].is_zero() {
                let c = a[i].clone();
                for j in 0..=d {
                    let t = &c * &h[j];
                    a[i - d + j] -= t;
                }
                q[i - d] = c;
            }
        }
    }
    a.truncate(d);
    (ptrim(q), ptrim(a))
}

pub fn pmod_monic(a: &[Z], h: &[Z]) -> Poly {
    let d = h.len() - 1;
    if a.len() <= d {
        return ptrim(a.to_vec());
    }
    let mut a: Vec<Z> = a.to_vec();
    for i in (d..a.len()).rev() {
        if !a[i].is_zero() {
            let c = std::mem::take(&mut a[i]);
            for j in 0..d {
                if !h[j].is_zero() {
                    let t = &c * &h[j];
                    a[i - d + j] -= t;
                }
            }
        }
    }
    a.truncate(d);
    ptrim(a)
}

/// sum_k coeffs[k] * polys[k]
pub fn lin(coeffs: &[Z], polys: &[Poly]) -> Poly {
    let mut r: Poly = vec![];
    for (c, p) in coeffs.iter().zip(polys.iter()) {
        if !c.is_zero() {
            if r.len() < p.len() {
                r.resize(p.len(), Z::zero());
            }
            for (i, x) in p.iter().enumerate() {
                r[i] += c * x;
            }
        }
    }
    ptrim(r)
}

// =====================================================================================================================
// rational polynomials (only for gcds and Sturm sequences)
// =====================================================================================================================

pub type QPoly = Vec<Q>;

pub fn qtrim(mut p: QPoly) -> QPoly {
    while let Some(x) = p.last() {
        if x.is_zero() {
            p.pop();
        } else {
            break;
        }
    }
    p
}

pub fn to_q(p: &[Z]) -> QPoly {
    p.iter().map(|x| Q::int(x.clone())).collect()
}

pub fn qdivmod(a: &[Q], b: &[Q]) -> (QPoly, QPoly) {
    let mut a: QPoly = a.to_vec();
    let b = qtrim(b.to_vec());
    let mut q = vec![Q::zero(); (a.len() + 1).saturating_sub(b.len())];
    loop {
        a = qtrim(a);
        if a.len() < b.len() {
            break;
        }
        let c = a[a.len() - 1].div(&b[b.len() - 1]);
        let s = a.len() - b.len();
        for j in 0..b.len() {
            a[s + j] = a[s + j].sub(&c.mul(&b[j]));
        }
        q[s] = c;
        a = qtrim(a);
        if a.is_empty() {
            break;
        }
    }
    (qtrim(q), qtrim(a))
}

pub fn qgcd(a: &[Q], b: &[Q]) -> QPoly {
    let mut a = qtrim(a.to_vec());
    let mut b = qtrim(b.to_vec());
    while !b.is_empty() {
        let r = qdivmod(&a, &b).1;
        a = b;
        b = r;
    }
    if a.is_empty() {
        return a;
    }
    let lc = a[a.len() - 1].clone();
    a.iter().map(|x| x.div(&lc)).collect()
}

/// sign of p(x) for a rational x
pub fn qsign_at(p: &[Q], x: &Q) -> i32 {
    let mut r = Q::zero();
    for c in p.iter().rev() {
        r = r.mul(x).add(c);
    }
    r.sign()
}

/// positive multiple of a rational polynomial with coprime integer coefficients
pub fn to_int_poly(p: &[Q]) -> Poly {
    let mut den = Z::one();
    for c in p {
        den = den.lcm(&c.d);
    }
    let q: Vec<Z> = p.iter().map(|c| &c.n * (&den / &c.d)).collect();
    let mut g = Z::zero();
    for c in &q {
        g = g.gcd(c);
    }
    if g.is_zero() {
        q
    } else {
        q.iter().map(|c| c / &g).collect()
    }
}

// =====================================================================================================================
// integer matrices
// =====================================================================================================================

pub fn zeros(n: usize, m: usize) -> Mat {
    vec![vec![Z::zero(); m]; n]
}

pub fn identity(n: usize) -> Mat {
    let mut m = zeros(n, n);
    for i in 0..n {
        m[i][i] = Z::one();
    }
    m
}

pub fn mat_mul(a: &Mat, b: &Mat) -> Mat {
    let n = a.len();
    let l = b.len();
    let m = if l > 0 { b[0].len() } else { 0 };
    let mut out = zeros(n, m);
    for i in 0..n {
        for k in 0..l {
            let x = &a[i][k];
            if x.is_zero() {
                continue;
            }
            for j in 0..m {
                let y = &b[k][j];
                if !y.is_zero() {
                    out[i][j] += x * y;
                }
            }
        }
    }
    out
}

pub fn transpose(a: &Mat) -> Mat {
    if a.is_empty() {
        return vec![];
    }
    (0..a[0].len()).map(|j| a.iter().map(|r| r[j].clone()).collect()).collect()
}

pub fn neg_mat(a: &Mat) -> Mat {
    a.iter().map(|r| r.iter().map(|x| -x).collect()).collect()
}

pub fn inv_unitri(u: &Mat) -> Mat {
    let n = u.len();
    let mut x = zeros(n, n);
    for j in 0..n {
        for i in (0..n).rev() {
            let mut s = Z::zero();
            for k in i + 1..n {
                if !u[i][k].is_zero() && !x[k][j].is_zero() {
                    s += &u[i][k] * &x[k][j];
                }
            }
            x[i][j] = if i == j { Z::one() - s } else { -s };
        }
    }
    x
}

/// Faddeev-LeVerrier: charpoly f of c (lowest degree first, monic) and integer matrices B_0..B_{n-1} with
/// adj(x I - c) = sum_k x^(n-1-k) B_k.
pub fn fl_adjugate(c: &Mat) -> (Poly, Vec<Mat>) {
    let n = c.len();
    let mut bs = vec![identity(n)];
    let mut a = vec![Z::one()];
    for k in 1..=n {
        let ab = mat_mul(c, bs.last().unwrap());
        let mut tr = Z::zero();
        for i in 0..n {
            tr += &ab[i][i];
        }
        let (qq, rr) = tr.div_rem(&Z::from(k as u64));
        assert!(rr.is_zero(), "Faddeev-LeVerrier: trace not divisible");
        let ak = -qq;
        if k < n {
            let mut nb = ab;
            for i in 0..n {
                nb[i][i] += &ak;
            }
            bs.push(nb);
        }
        a.push(ak);
    }
    a.reverse();
    (a, bs)
}

/// exact determinant (Bareiss, fraction free)
pub fn det(a: &Mat) -> Z {
    let n = a.len();
    if n == 0 {
        return Z::one();
    }
    let mut m = a.clone();
    let mut sign = Z::one();
    let mut prev = Z::one();
    for k in 0..n - 1 {
        if m[k][k].is_zero() {
            let p = (k + 1..n).find(|&r| !m[r][k].is_zero());
            match p {
                None => return Z::zero(),
                Some(p) => {
                    m.swap(k, p);
                    sign = -sign;
                }
            }
        }
        for i in k + 1..n {
            for j in k + 1..n {
                let v = &m[i][j] * &m[k][k] - &m[i][k] * &m[k][j];
                m[i][j] = v / &prev;
            }
        }
        prev = m[k][k].clone();
    }
    sign * &m[n - 1][n - 1]
}

/// machine-word version of int_inverse: Some(result) when every intermediate fits (checked i128), None to fall back
fn int_inverse_small(g: &Mat) -> Option<Option<Mat>> {
    let n = g.len();
    if n == 0 || n > 8 {
        return None;
    }
    let mut c = vec![0i128; n * n];
    for i in 0..n {
        for j in 0..n {
            if g[i][j].bits() > 40 {
                return None;
            }
            c[i * n + j] = i128::try_from(&g[i][j]).ok()?;
        }
    }
    // Faddeev-LeVerrier with checked arithmetic
    let mut b = vec![0i128; n * n];
    for i in 0..n {
        b[i * n + i] = 1;
    }
    let mut ak: i128 = 0;
    for k in 1..=n {
        let mut ab = vec![0i128; n * n];
        for i in 0..n {
            for j in 0..n {
                let mut acc: i128 = 0;
                for l in 0..n {
                    acc = acc.checked_add(c[i * n + l].checked_mul(b[l * n + j])?)?;
                }
                ab[i * n + j] = acc;
            }
        }
        let mut tr: i128 = 0;
        for i in 0..n {
            tr = tr.checked_add(ab[i * n + i])?;
        }
        if tr % (k as i128) != 0 {
            return None;
        }
        ak = -(tr / k as i128);
        if k < n {
            for i in 0..n {
                ab[i * n + i] = ab[i * n + i].checked_add(ak)?;
            }
            b = ab;
        }
    }
    // det G = (-1)^n f(0) = (-1)^n a_n ; adj G = (-1)^(n-1) B_{n-1}
    let d = if n % 2 == 0 { ak } else { -ak };
    if d != 1 && d != -1 {
        return Some(None);
    }
    let s: i128 = if (n - 1) % 2 == 0 { d } else { -d };
    Some(Some((0..n).map(|i| (0..n).map(|j| Z::from(b[i * n + j] * s)).collect()).collect()))
}

/// the inverse of an integer matrix if it is an integer matrix (i.e. det = +-1), else None
pub fn int_inverse(g: &Mat) -> Option<Mat> {
    if let Some(r) = int_inverse_small(g) {
        return r;
    }
    let n = g.len();
    let (f, bs) = fl_adjugate(g);
    // f(0) = det(-G) = (-1)^n det G ; adj(-G) = B_{n-1} = (-1)^(n-1) adj(G)
    let d = if n % 2 == 0 { f[0].clone() } else { -&f[0] };
    if !d.is_one() && !(-&d).is_one() {
        return None;
    }
    // G^{-1} = adj(G) / det = adj(G) * det ; adj(G) = (-1)^(n-1) B_{n-1}
    let s: Z = if (n - 1) % 2 == 0 { d } else { -d };
    Some(bs[n - 1].iter().map(|r| r.iter().map(|x| x * &s).collect()).collect())
}

pub fn max_abs_bits(v: &[Z]) -> u64 {
    v.iter().map(|x| x.bits()).max().unwrap_or(0)
}

pub fn abs_max(v: &[Z]) -> Z {
    let mut m = Z::zero();
    for x in v {
        if x.abs() > m {
            m = x.abs();
        }
    }
    m
}
