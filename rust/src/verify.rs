//! Independent exact check of a certificate (does not use the search code).

use crate::arith::*;
use crate::quiver::*;
use crate::Certificate;
use num_traits::{One, Signed, Zero};

pub fn is_real_root(v: &[Z], s0: &Mat) -> bool {
    let n = v.len();
    let mut v: Vec<Z> = v.to_vec();
    if v.iter().all(|x| x.is_zero()) {
        return false;
    }
    if v.iter().all(|x| !is_pos(x)) {
        v = pneg(&v);
    }
    if !v.iter().all(|x| !is_neg(x)) {
        return false;
    }
    let mut q = Z::zero();
    for i in 0..n {
        for j in 0..n {
            q += &v[i] * &s0[i][j] * &v[j];
        }
    }
    if q != z(2) {
        return false;
    }
    loop {
        let sum: Z = v.iter().sum();
        if sum <= Z::one() {
            break;
        }
        let mut found = false;
        for i in 0..n {
            let a: Z = (0..n).map(|j| &s0[i][j] * &v[j]).sum();
            if is_pos(&a) {
                v[i] -= &a;
                if is_neg(&v[i]) {
                    return false;
                }
                found = true;
                break;
            }
        }
        if !found {
            return false;
        }
    }
    true
}

fn refl_matrix(v: &[Z], s0: &Mat) -> Mat {
    let n = v.len();
    let sv: Vec<Z> = (0..n).map(|i| (0..n).map(|j| &s0[i][j] * &v[j]).sum()).collect();
    (0..n)
        .map(|i| (0..n).map(|j| (if i == j { Z::one() } else { Z::zero() }) - &v[i] * &sv[j]).collect())
        .collect()
}

/// exact check of a certificate, independent of the search -> (ok, message)
pub fn verify_certificate(b: &Mat, cert: &Certificate) -> (bool, String) {
    let n = b.len();
    match cert {
        Certificate::AcyclicInput { .. } => {
            let ok = is_acyclic(b);
            (ok, if ok { "input is acyclic" } else { "input is not acyclic" }.into())
        }
        Certificate::MutationPath { path, acyclic } => {
            let mut x = b.clone();
            for &k in path {
                x = mutate(&x, k);
            }
            let ok = is_acyclic(&x) && x == *acyclic;
            (ok, if ok { "mutation sequence ends at an acyclic quiver" } else { "mutation sequence check FAILED" }.into())
        }
        Certificate::CVectors(c) => {
            let sigma = &c.order;
            let b0 = &c.acyclic;
            let v = &c.c_vectors;
            let mut ss = sigma.clone();
            ss.sort();
            if ss != (0..n).collect::<Vec<_>>() {
                return (false, "order is not a permutation".into());
            }
            if let Err(e) = check_skew(b0) {
                return (false, format!("acyclic quiver: {}", e));
            }
            if b0.len() != n || v.len() != n || v.iter().any(|r| r.len() != n) {
                return (false, "wrong dimensions".into());
            }
            for i in 0..n {
                for j in i + 1..n {
                    if is_neg(&b0[i][j]) {
                        return (false, "acyclic quiver not topologically labelled".into());
                    }
                }
            }
            let u0 = companion(b0, &(0..n).collect::<Vec<_>>());
            let s0 = sym(&u0);
            let mut signs = vec![];
            for vv in v {
                let anynz = vv.iter().any(|x| !x.is_zero());
                if anynz && vv.iter().all(|x| !is_neg(x)) {
                    signs.push(1);
                } else if anynz && vv.iter().all(|x| !is_pos(x)) {
                    signs.push(-1);
                } else {
                    return (false, "a c-vector is not sign-coherent".into());
                }
                if !is_real_root(vv, &s0) {
                    return (false, "a c-vector is not a real root".into());
                }
            }
            if det(v).abs() != Z::one() {
                return (false, "c-vectors are not a unimodular basis".into());
            }
            let form = |m: &Mat, x: &[Z], y: &[Z]| -> Z {
                let mut s = Z::zero();
                for i in 0..n {
                    for j in 0..n {
                        s += &x[i] * &m[i][j] * &y[j];
                    }
                }
                s
            };
            for a in 0..n {
                for bb in a + 1..n {
                    if signs[a] == signs[bb] && is_pos(&form(&s0, &v[a], &v[bb])) {
                        return (false, "ST condition (2) fails".into());
                    }
                }
            }
            let order: Vec<usize> =
                (0..n).filter(|&k| signs[k] == 1).chain((0..n).filter(|&k| signs[k] == -1)).collect();
            let mut p = identity(n);
            for &k in &order {
                p = mat_mul(&p, &refl_matrix(&v[k], &s0));
            }
            let mut e = identity(n);
            for i in 0..n {
                let ei: Vec<Z> = (0..n).map(|j| if j == i { Z::one() } else { Z::zero() }).collect();
                e = mat_mul(&e, &refl_matrix(&ei, &s0));
            }
            if p != e {
                return (false, "ST condition (3) fails".into());
            }
            for a in 0..n {
                for bb in 0..n {
                    if form(&u0, &v[bb], &v[a]) - form(&u0, &v[a], &v[bb]) != b[sigma[a]][sigma[bb]] {
                        return (false, "exchange matrix mismatch".into());
                    }
                }
            }
            if !c.path_end.is_empty() || !c.path.is_empty() {
                let mut x = b.clone();
                for &k in &c.path {
                    x = mutate(&x, k);
                }
                if !(is_acyclic(&x) && x == c.path_end) {
                    return (false, "mutation sequence check FAILED".into());
                }
            }
            (true, "c-vectors of a seed of the acyclic quiver with exchange matrix B (Speyer-Thomas Thm 1.4 + Thm 7.2)".into())
        }
    }
}
