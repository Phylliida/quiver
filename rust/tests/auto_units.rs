//! The building blocks of orders = auto against the Python reference (tests/data/auto_units.jsonl, written by
//! tests/gen_auto_units.py): vortex and 3-/4-subquiver filters, fork points, the combinatorial YES search, chordless
//! cycles, Lambda(B) classes (brute force for n <= 8, flips for n >= 9), G(sigma) and the Coxeter-polynomial
//! candidates. Run with `cargo test --release --test auto_units`.

use mutation_acyclic::arith::*;
use mutation_acyclic::auto::*;
use mutation_acyclic::json::*;
use mutation_acyclic::order::{Ctx, ExactOrder, OrderType};
use mutation_acyclic::quiver::*;

/// the raw JSON text of field `key` (the generator writes flat objects with keys fn, u, [f,] out; out is last)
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
    // a (possibly nested) list of integers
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

fn uvec_opt(v: Option<usize>) -> J {
    v.map_or(J::Null, J::u)
}

fn sub_json(s: Option<(Vec<usize>, &'static str)>) -> J {
    match s {
        None => J::Null,
        Some((v, how)) => J::Arr(vec![J::uvec(&v), J::s(how)]),
    }
}

#[test]
fn auto_building_blocks_match_python() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/auto_units.jsonl");
    let text = std::fs::read_to_string(path).expect("tests/data/auto_units.jsonl (run tests/gen_auto_units.py)");
    let mut counts: std::collections::BTreeMap<String, (usize, usize)> = Default::default();
    let mut failures = vec![];
    for line in text.lines().filter(|l| !l.trim().is_empty()) {
        let f = field(line, "fn").unwrap().trim_matches('"').to_string();
        let u = tree_to_vec(&parse_int_tree(field(line, "u").unwrap()).unwrap()).unwrap();
        let b = from_upper(&u).unwrap();
        let want = field(line, "out").unwrap();
        let mut ctx = Ctx::new();
        let got: J = match f.as_str() {
            "vortex" => uvec_opt(vortex_filter(&b)),
            "fork" => uvec_opt(fork_point(&b)),
            "sub3" => sub_json(subquiver_filter(&b, 3, &mut ctx)),
            "sub4" => sub_json(subquiver_filter(&b, 4, &mut ctx)),
            "comb" => match combinatorial_yes(&b, 400) {
                None => J::Null,
                Some((p, x)) => J::Arr(vec![J::uvec(&p), J::zvec(&upper(&x), false)]),
            },
            "cycles" => J::Arr(chordless_cycles(&b).iter().map(|c| J::uvec(c)).collect()),
            "classes" => J::Arr(lambda_classes(&b).iter().map(|c| J::uvec(c)).collect()),
            "gset" => {
                let cls = lambda_classes(&b);
                J::Arr(
                    cls.iter()
                        .take(12)
                        .map(|o| {
                            let od = ExactOrder::new(&b, o, &mut ctx);
                            let (t, g) = match od.typ {
                                OrderType::Unit => ("unit", J::Null),
                                OrderType::None => ("none", J::Null),
                                OrderType::Wild => ("wild", J::Bool(g_set_nonempty(&od))),
                            };
                            J::Arr(vec![J::uvec(o), J::s(t), g])
                        })
                        .collect(),
                )
            }
            "cand" => {
                let fv = tree_to_vec(&parse_int_tree(field(line, "f").unwrap()).unwrap()).unwrap();
                match coxeter_candidates(&fv, 300000) {
                    None => J::Null,
                    Some(c) => J::Arr(c.iter().map(|t| J::zvec(t, false)).collect()),
                }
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
    assert!(counts.len() >= 9, "all building blocks covered");
}

#[test]
fn combinations_match_itertools() {
    assert_eq!(combinations(4, 2), vec![vec![0, 1], vec![0, 2], vec![0, 3], vec![1, 2], vec![1, 3], vec![2, 3]]);
    assert_eq!(combinations(3, 0), vec![Vec::<usize>::new()]);
    assert_eq!(combinations(3, 3), vec![vec![0, 1, 2]]);
    assert!(combinations(2, 3).is_empty());
    assert_eq!(combinations(7, 3).len(), 35);
}

#[test]
fn small_quivers() {
    // Markov quiver: mutation-cyclic triangle (BBH); FN quiver Q: NO via its Markov subquiver
    let m = from_upper(&[z(2), z(-2), z(2)]).unwrap();
    assert!(bbh_mutation_cyclic(&m));
    let fnq = from_upper(&[1, 2, -2, 0, -2, 2].iter().map(|&x| z(x)).collect::<Vec<_>>()).unwrap();
    let mut ctx = Ctx::new();
    assert_eq!(subquiver_filter(&fnq, 3, &mut ctx).map(|s| s.0), Some(vec![0, 2, 3]));
}
