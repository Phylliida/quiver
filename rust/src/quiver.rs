//! Quivers (skew-symmetric integer matrices): mutation, acyclicity, components, canonical forms, companions.

use crate::arith::*;
use num_traits::{One, Signed, Zero};
use std::collections::HashSet;

pub fn check_skew(b: &Mat) -> Result<(), String> {
    let n = b.len();
    if b.iter().any(|r| r.len() != n) {
        return Err("B must be square".into());
    }
    for i in 0..n {
        for j in 0..n {
            if b[i][j] != -&b[j][i] {
                return Err("B must be skew-symmetric".into());
            }
        }
    }
    Ok(())
}

pub fn from_upper(q: &[Z]) -> Result<Mat, String> {
    // n (n-1)/2 = len
    let mut n = 0usize;
    while n * (n.saturating_sub(1)) / 2 < q.len() {
        n += 1;
    }
    if n * n.saturating_sub(1) / 2 != q.len() {
        return Err("upper tuple has wrong length".into());
    }
    if q.is_empty() {
        n = 1; // Python: round((1 + 1) / 2) = 1
    }
    let mut b = zeros(n, n);
    let mut p = 0;
    for i in 0..n {
        for j in i + 1..n {
            b[i][j] = q[p].clone();
            b[j][i] = -&q[p];
            p += 1;
        }
    }
    Ok(b)
}

pub fn upper(b: &Mat) -> Vec<Z> {
    let n = b.len();
    let mut out = vec![];
    for i in 0..n {
        for j in i + 1..n {
            out.push(b[i][j].clone());
        }
    }
    out
}

pub fn mutate(b: &Mat, k: usize) -> Mat {
    let n = b.len();
    let mut b2 = zeros(n, n);
    for i in 0..n {
        for j in 0..n {
            if i == k || j == k {
                b2[i][j] = -&b[i][j];
            } else {
                let a = &b[i][k];
                let c = &b[k][j];
                if is_pos(a) && is_pos(c) {
                    b2[i][j] = &b[i][j] + a * c;
                } else if is_neg(a) && is_neg(c) {
                    b2[i][j] = &b[i][j] - a * c;
                } else {
                    b2[i][j] = b[i][j].clone();
                }
            }
        }
    }
    b2
}

pub fn is_acyclic(b: &Mat) -> bool {
    let n = b.len();
    let mut rem: Vec<bool> = vec![true; n];
    let mut left = n;
    while left > 0 {
        let mut src = None;
        for v in 0..n {
            if rem[v] && (0..n).all(|w| !rem[w] || !is_pos(&b[w][v])) {
                src = Some(v);
                break;
            }
        }
        match src {
            None => return false,
            Some(v) => {
                rem[v] = false;
                left -= 1;
            }
        }
    }
    true
}

pub fn components(b: &Mat) -> Vec<Vec<usize>> {
    let n = b.len();
    let mut seen = vec![false; n];
    let mut comps = vec![];
    for s0 in 0..n {
        if seen[s0] {
            continue;
        }
        let mut comp = vec![s0];
        seen[s0] = true;
        let mut st = vec![s0];
        while let Some(i) = st.pop() {
            for j in 0..n {
                if !b[i][j].is_zero() && !seen[j] {
                    seen[j] = true;
                    comp.push(j);
                    st.push(j);
                }
            }
        }
        comp.sort();
        comps.push(comp);
    }
    comps
}

pub fn is_connected(b: &Mat) -> bool {
    components(b).len() <= 1
}

/// all permutations of 0..n in lexicographic order (same order as itertools.permutations(range(n)))
pub struct Perms {
    a: Vec<usize>,
    first: bool,
    done: bool,
}
impl Perms {
    pub fn new(n: usize) -> Perms {
        Perms { a: (0..n).collect(), first: true, done: false }
    }
    pub fn of(v: Vec<usize>) -> Perms {
        Perms { a: v, first: true, done: false }
    }
}
impl Iterator for Perms {
    type Item = Vec<usize>;
    fn next(&mut self) -> Option<Vec<usize>> {
        if self.done {
            return None;
        }
        if self.first {
            self.first = false;
            return Some(self.a.clone());
        }
        let n = self.a.len();
        if n < 2 {
            self.done = true;
            return None;
        }
        let mut i = n as isize - 2;
        while i >= 0 && self.a[i as usize] >= self.a[i as usize + 1] {
            i -= 1;
        }
        if i < 0 {
            self.done = true;
            return None;
        }
        let i = i as usize;
        let mut j = n - 1;
        while self.a[j] <= self.a[i] {
            j -= 1;
        }
        self.a.swap(i, j);
        self.a[i + 1..].reverse();
        Some(self.a.clone())
    }
}

pub fn canonical(b: &Mat) -> Vec<Z> {
    let n = b.len();
    let mut best: Option<Vec<Z>> = None;
    for p in Perms::new(n) {
        let mut t = Vec::with_capacity(n * (n.saturating_sub(1)) / 2);
        let mut worse = false;
        // build lexicographically, abandoning as soon as it exceeds the best so far
        let mut equal_so_far = best.is_some();
        'outer: for i in 0..n {
            for j in i + 1..n {
                let x = &b[p[i]][p[j]];
                if equal_so_far {
                    let bx = &best.as_ref().unwrap()[t.len()];
                    if x > bx {
                        worse = true;
                        break 'outer;
                    }
                    if x < bx {
                        equal_so_far = false;
                    }
                }
                t.push(x.clone());
            }
        }
        if worse {
            continue;
        }
        if best.is_none() || !equal_so_far {
            best = Some(t);
        }
    }
    best.unwrap_or_default()
}

/// canonical representative of the sink/source reflection class of an acyclic quiver (Caldero-Keller)
pub fn reflection_class(b0: &Mat) -> Vec<Z> {
    let n = b0.len();
    let mut seen: HashSet<Vec<Z>> = HashSet::new();
    seen.insert(canonical(b0));
    let mut stack = vec![b0.clone()];
    while let Some(x) = stack.pop() {
        for v in 0..n {
            let sink = (0..n).all(|w| !is_pos(&x[v][w]));
            let source = (0..n).all(|w| !is_neg(&x[v][w]));
            if sink || source {
                let y = mutate(&x, v);
                let cy = canonical(&y);
                if !seen.contains(&cy) {
                    seen.insert(cy);
                    stack.push(y);
                }
            }
        }
    }
    seen.into_iter().min().unwrap()
}

pub fn companion(b: &Mat, order: &[usize]) -> Mat {
    let n = b.len();
    let mut u = zeros(n, n);
    for a in 0..n {
        for c in 0..n {
            u[a][c] = if a == c {
                Z::one()
            } else if a < c {
                -&b[order[a]][order[c]]
            } else {
                Z::zero()
            };
        }
    }
    u
}

pub fn coxeter(u: &Mat) -> Mat {
    neg_mat(&mat_mul(&inv_unitri(u), &transpose(u)))
}

pub fn coxeter_inverse(u: &Mat) -> Mat {
    neg_mat(&mat_mul(&transpose(&inv_unitri(u)), u))
}

pub fn sym(u: &Mat) -> Mat {
    let n = u.len();
    (0..n).map(|i| (0..n).map(|j| &u[i][j] + &u[j][i]).collect()).collect()
}

pub fn proper_cyclic_orders(b: &Mat) -> Vec<Vec<usize>> {
    let n = b.len();
    let mut res = vec![];
    if n == 0 {
        return res;
    }
    for rest in Perms::of((1..n).collect()) {
        let mut perm = vec![0];
        perm.extend(rest);
        let mut pos = vec![0usize; n];
        for (i, &v) in perm.iter().enumerate() {
            pos[v] = i;
        }
        let md = |x: isize| -> usize { (((x % n as isize) + n as isize) % n as isize) as usize };
        let mut ok = true;
        'v: for v in 0..n {
            let ins: Vec<usize> = (0..n).filter(|&a| is_pos(&b[a][v])).collect();
            let outs: Vec<usize> = (0..n).filter(|&c| is_pos(&b[v][c])).collect();
            for &a in &ins {
                for &c in &outs {
                    if !(md(pos[v] as isize - pos[a] as isize) < md(pos[c] as isize - pos[a] as isize)) {
                        ok = false;
                        break 'v;
                    }
                }
            }
        }
        if ok {
            res.push(perm);
        }
    }
    res
}

pub fn proper_rotations(b: &Mat) -> Vec<Vec<usize>> {
    let n = b.len();
    let mut out = vec![];
    let mut seen = HashSet::new();
    for p in proper_cyclic_orders(b) {
        for r in 0..n {
            let mut o = p[r..].to_vec();
            o.extend_from_slice(&p[..r]);
            if seen.insert(o.clone()) {
                out.push(o);
            }
        }
    }
    out
}

pub fn max_abs_entry(b: &Mat) -> Z {
    let mut m = Z::zero();
    for r in b {
        for x in r {
            if x.abs() > m {
                m = x.abs();
            }
        }
    }
    m
}
