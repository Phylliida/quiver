//! The building blocks of SELECT against the Python reference (tests/data/select_units.jsonl, written by
//! tests/gen_select_units.py): chordless_cycle_basis, winding_order, linear_extension, and the Perron rule data
//! (signs of z^+ and z^-, flip potential, selected order, sign test). Run with
//! `cargo test --release --test select_units`.

use mutation_acyclic::auto::*;
use mutation_acyclic::json::*;
use mutation_acyclic::order::{Ctx, ExactOrder, OrderType};
use mutation_acyclic::quiver::*;

fn field<'a>(line: &'a str, key: &str) -> Option<&'a str> {
    let pat = format!("\"{}\": ", key);
    let start = line.find(&pat)? + pat.len();
    if key == "out" {
        return Some(&line[start..line.len() - 1]);
    }
    let rest = &line[start..];
    if rest.starts_with('"') {
        let end = rest[1..].find('"')? + 2;
        return Some(&rest[..end]);
    }
    let mut depth = 0;
    for (i, c) in rest.char_indices() {
        match c {
            '[' => depth += 1,
            ']' => {
                depth -= 1;
                if depth == 0 {
                    return Some(&rest[..=i]);
                }
            }
            _ => {}
        }
    }
    None
}

fn ivec(v: &[i32]) -> J {
    J::Arr(v.iter().map(|&x| J::i(x as i64)).collect())
}

#[test]
fn select_building_blocks_match_python() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/select_units.jsonl");
    let text = std::fs::read_to_string(path).expect("tests/data/select_units.jsonl (run tests/gen_select_units.py)");
    let mut counts: std::collections::BTreeMap<String, (usize, usize)> = Default::default();
    let mut failures = vec![];
    for line in text.lines().filter(|l| !l.trim().is_empty()) {
        let f = field(line, "fn").unwrap().trim_matches('"').to_string();
        let u = tree_to_vec(&parse_int_tree(field(line, "u").unwrap()).unwrap()).unwrap();
        let b = from_upper(&u).unwrap();
        let n = b.len();
        let want = field(line, "out").unwrap();
        let got: J = match f.as_str() {
            "basis" => J::Arr(chordless_cycle_basis(&b).iter().map(|c| J::uvec(c)).collect()),
            "wind" => winding_order(&b).map_or(J::Null, |o| J::uvec(&o)),
            "linext" => {
                let o0 = orientation(&b, &winding_order(&b).unwrap());
                J::uvec(&linear_extension(&o0).unwrap())
            }
            "perron" => {
                let mut ctx = Ctx::new();
                let o0 = orientation(&b, &winding_order(&b).unwrap());
                let od0 = ExactOrder::new_dom(&b, &linear_extension(&o0).unwrap(), &mut ctx, false);
                let t = match od0.typ {
                    OrderType::Unit => "unit",
                    OrderType::None => "none",
                    OrderType::Wild => "wild",
                };
                let mut out = vec![J::s(t)];
                if od0.typ == OrderType::Wild {
                    for zi in 0..2 {
                        let zv = perron_vectors(&od0);
                        let s: Vec<i32> = {
                            let rc = od0.rho_rc();
                            let mut r = rc.borrow_mut();
                            zv[zi].iter().map(|p| r.sign(p)).collect()
                        };
                        let mut row = vec![ivec(&s)];
                        if !s.contains(&0) {
                            let o: Vec<Vec<bool>> = (0..n)
                                .map(|x| (0..n).map(|y| (o0[x][y] && s[x] == s[y]) || (o0[y][x] && s[x] != s[y])).collect())
                                .collect();
                            let k = flip_potential(&b, &o0, &o);
                            row.push(k.as_ref().map_or(J::Null, |k| J::Arr(k.iter().map(|&x| J::i(x)).collect())));
                            if k.is_some() {
                                let lo = linear_extension(&o).unwrap();
                                let od = ExactOrder::new_dom(&b, &lo, &mut ctx, false);
                                row.push(J::uvec(&lo));
                                row.push(J::Bool(sign_test(&od, if zi == 0 { &od.lp } else { &od.lm })));
                            }
                        }
                        out.push(J::Arr(row));
                    }
                }
                J::Arr(out)
            }
            other => panic!("unknown fn {}", other),
        };
        let g = got.dump(None);
        let e = counts.entry(f.clone()).or_default();
        e.0 += 1;
        if g != want {
            e.1 += 1;
            failures.push(format!("{} {:?}: want {} got {}", f, u, want, g));
        }
    }
    for (f, (n, bad)) in &counts {
        println!("{:8} {:5} cases {:3} mismatches", f, n, bad);
    }
    for x in failures.iter().take(20) {
        println!("MISMATCH {}", x);
    }
    assert!(failures.is_empty(), "{} mismatches", failures.len());
    assert_eq!(counts.len(), 4, "all building blocks covered");
}

/// the lazily computed caps: the log2 lower bounds used by the descents hold (and are reasonably tight)
#[test]
fn caps_log2_lower_bounds_hold() {
    use mutation_acyclic::arith::z;
    for n in 2..=16usize {
        for beta in [1i64, 2, 3, 5, 40] {
            let (ln, le) = mutation_acyclic::caps_log2_lower(n, &z(beta));
            let (nc, ec) = mutation_acyclic::uniform_caps(n, &z(beta));
            assert!(ln <= nc.bits() - 1 && le <= ec.bits() - 1, "n {} beta {}: {} {} vs {} {}", n, beta, ln, le, nc.bits(), ec.bits());
            // tightness only decides how early the exact caps get computed (never, in practice)
            assert!(2 * le >= ec.bits() - 1, "loose bound n {} beta {}: {} vs {}", n, beta, le, ec.bits());
        }
    }
}

/// the integer (primitive pseudo-remainder) Sturm sequence and squarefree part give the same isolating intervals and
/// polynomials as the reference's rational ones, on the Coxeter polynomials of the quivers of select_units.jsonl (several orders each)
#[test]
fn integer_sturm_matches_rational() {
    use mutation_acyclic::arith::*;
    use mutation_acyclic::order::*;
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/select_units.jsonl");
    let text = std::fs::read_to_string(path).unwrap();
    let (mut tested, mut seen) = (0, std::collections::HashSet::new());
    for line in text.lines().filter(|l| l.contains("\"fn\": \"basis\"")) {
        let u = tree_to_vec(&parse_int_tree(field(line, "u").unwrap()).unwrap()).unwrap();
        let b = from_upper(&u).unwrap();
        let n = b.len();
        if n > 14 {
            continue;
        }
        for rot in 0..3usize {
            let order: Vec<usize> = (0..n).map(|i| (i * (rot + 1) + rot) % n).collect();
            let mut o2 = order.clone();
            o2.sort();
            o2.dedup();
            if o2.len() != n {
                continue;
            }
            let f = fl_adjugate(&coxeter(&companion(&b, &order))).0;
            let g = strip_cyclotomic(&f);
            if g.len() <= 1 || !seen.insert(g.clone()) {
                continue;
            }
            let h = squarefree_part(&g);
            assert_eq!(h, squarefree_part_q(&g), "squarefree part of {:?}", g);
            let gg = pmul(&g, &pmul(&g, &h));
            assert_eq!(squarefree_part(&gg), squarefree_part_q(&gg), "squarefree part of {:?}", gg);
            let (a, c) = (largest_root_above_one(&h), largest_root_above_one_q(&h));
            assert_eq!(format!("{:?}", a.map(|x| (x.0.to_string_py(), x.1.to_string_py()))),
                       format!("{:?}", c.map(|x| (x.0.to_string_py(), x.1.to_string_py()))), "h = {:?}", h);
            tested += 1;
        }
    }
    println!("integer Sturm: {} polynomials", tested);
    assert!(tested > 300);
}
