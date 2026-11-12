//! Command line: decide whether a quiver is mutation-acyclic (exact, always terminates).
//!
//!   mutation-acyclic '[[0,1,-2],[-1,0,1],[2,-1,0]]'
//!   mutation-acyclic --upper=1,2,-2,0,-2,2          (b_12, b_13, ..., b_1n, b_23, ..., b_{n-1,n})
//!   mutation-acyclic --orders all ...                 (default auto; all; proper)
//!   mutation-acyclic --selftest
//!   mutation-acyclic --batch cases.jsonl            (one upper tuple per line; JSON lines out, for testing)

use mutation_acyclic::arith::*;
use mutation_acyclic::json::*;
use mutation_acyclic::quiver::*;
use mutation_acyclic::*;
use std::io::{BufRead, Write};


const USAGE: &str = "usage: mutation-acyclic [MATRIX] [--upper=B12,B13,...] [--orders auto|all|proper] [--json] [--selftest]
                        [--batch FILE] [--no-verify]

Decide whether a quiver is mutation-acyclic (exact arithmetic, always terminates, answer YES or NO).

  MATRIX            skew-symmetric integer matrix, e.g. '[[0,1,-2],[-1,0,1],[2,-1,0]]'
  --upper=LIST      upper-triangle entries b_12,b_13,...,b_1n,b_23,...,b_{n-1,n} (comma separated)
  --orders auto     (default) the guaranteed decision, fastest: one linear order per class of Lambda(B)
                    (Theorem P), rigorous NO filters, interleaved descents (write-up Section 7)
  --orders all      all n! linear orders: the guaranteed decision of Section 6 (slower)
  --orders proper   rotations of proper cyclic orders only: a heuristic, its NO answers are not proved
  --json            print the result as JSON
  --selftest        run the self-test (same cases as the Python reference)
  --batch FILE      decide every upper tuple in FILE (JSON lines); print one JSON line per case
  --no-verify       skip the independent re-check of YES certificates";

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let rc = run(args);
    mutation_acyclic::prof::dump();
    std::process::exit(rc);
}

fn run(args: Vec<String>) -> i32 {
    let mut matrix: Option<String> = None;
    let mut upper_s: Option<String> = None;
    let mut orders = Orders::Auto;
    let mut json = false;
    let mut selftest_f = false;
    let mut batch: Option<String> = None;
    let mut verify = true;
    let mut i = 0;
    let take = |i: &mut usize, name: &str, args: &[String]| -> Result<String, String> {
        let a = &args[*i];
        if let Some(v) = a.strip_prefix(&format!("{}=", name)) {
            return Ok(v.to_string());
        }
        *i += 1;
        args.get(*i).cloned().ok_or(format!("{} needs a value", name))
    };
    while i < args.len() {
        let a = args[i].clone();
        let r: Result<(), String> = (|| {
            if a == "-h" || a == "--help" {
                println!("{}", USAGE);
                std::process::exit(0);
            } else if a == "--json" {
                json = true;
            } else if a == "--selftest" {
                selftest_f = true;
            } else if a == "--no-verify" {
                verify = false;
            } else if a == "--upper" || a.starts_with("--upper=") {
                upper_s = Some(take(&mut i, "--upper", &args)?);
            } else if a == "--orders" || a.starts_with("--orders=") {
                let v = take(&mut i, "--orders", &args)?;
                orders = match v.as_str() {
                    "auto" => Orders::Auto,
                    "all" => Orders::All,
                    "proper" => Orders::Proper,
                    _ => return Err("--orders must be 'auto', 'all' or 'proper'".into()),
                };
            } else if a == "--batch" || a.starts_with("--batch=") {
                batch = Some(take(&mut i, "--batch", &args)?);
            } else if a.starts_with("--") {
                return Err(format!("unknown option {}", a));
            } else if matrix.is_none() {
                matrix = Some(a.clone());
            } else {
                return Err(format!("unexpected argument {}", a));
            }
            Ok(())
        })();
        if let Err(e) = r {
            eprintln!("{}\n\n{}", e, USAGE);
            return 2;
        }
        i += 1;
    }
    if selftest_f {
        return if selftest(true, &orders) { 0 } else { 1 };
    }
    if let Some(f) = batch {
        return run_batch(&f, &orders, verify);
    }
    let b: Mat = if let Some(u) = upper_s {
        let v: Result<Vec<Z>, _> = u.replace(' ', "").split(',').map(|x| x.parse::<Z>()).collect();
        match v.map_err(|e| e.to_string()).and_then(|v| from_upper(&v)) {
            Ok(b) => b,
            Err(e) => {
                eprintln!("bad --upper: {}", e);
                return 2;
            }
        }
    } else if let Some(m) = matrix {
        match parse_int_tree(&m).and_then(|t| tree_to_mat(&t)) {
            Ok(b) => b,
            Err(e) => {
                eprintln!("bad matrix: {}", e);
                return 2;
            }
        }
    } else {
        eprintln!("give a matrix, --upper, or --selftest\n\n{}", USAGE);
        return 2;
    };
    match decide(&b, &orders, verify, None) {
        Ok(r) => {
            if json {
                println!("{}", r.to_json(false).dump(Some(1)));
            } else {
                println!("{}", report(&b, &r));
            }
            0
        }
        Err(e) => {
            eprintln!("error: {}", e);
            1
        }
    }
}

/// the test driver format of run_py.py / run_js.js: per component vertices, answer, reason, kind, path, end quiver
/// (upper tuple), reflection class, certificate data, and an independent application of the path
fn run_batch(file: &str, orders: &Orders, verify: bool) -> i32 {
    let fh = match std::fs::File::open(file) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("{}: {}", file, e);
            return 2;
        }
    };
    let stdout = std::io::stdout();
    for line in std::io::BufReader::new(fh).lines() {
        let line = line.unwrap();
        if line.trim().is_empty() {
            continue;
        }
        let q = parse_int_tree(&line).and_then(|t| tree_to_vec(&t)).expect("bad case line");
        let b = from_upper(&q).expect("bad upper tuple");
        let t = now_secs();
        let r = decide(&b, orders, verify, None).expect("decide failed");
        let dt = now_secs() - t;
        let parts: Vec<(Vec<usize>, &DecideResult)> = match &r.components {
            Some(cs) => cs.iter().map(|(v, rc)| (v.clone(), rc)).collect(),
            None => vec![((0..b.len()).collect(), &r)],
        };
        let comps: Vec<J> = parts
            .iter()
            .map(|(comp, rc)| {
                let mut d: Vec<(&str, J)> =
                    vec![("vertices", J::uvec(comp)), ("answer", J::s(rc.answer)), ("reason", J::s(&rc.reason))];
                d.push(("stats", J::Obj(rc.stats.iter().map(|(k, x)| (k.to_string(), J::Num(x.to_string()))).collect())));
                if let Some(c) = &rc.certificate {
                    d.push(("kind", J::s(c.kind())));
                    if let Certificate::CVectors(cv) = c {
                        d.push(("acyclic", J::zmat(&cv.acyclic, false)));
                        d.push(("order", J::uvec(&cv.order)));
                        d.push(("m", J::i(cv.m)));
                        d.push(("s", J::s(&cv.s)));
                    }
                    let (path, end) = c.path_and_end();
                    let bc: Mat = comp.iter().map(|&i| comp.iter().map(|&j| b[i][j].clone()).collect()).collect();
                    let mut x = bc;
                    for &k in &path {
                        x = mutate(&x, k);
                    }
                    let applied_ok = is_acyclic(&x) && upper(&x) == upper(end);
                    d.push(("path", J::uvec(&path)));
                    d.push(("end", J::zvec(&upper(end), false)));
                    // reflection class: brute-force canonical forms, skipped for n > 8 (test-driver cost only)
                    d.push(("cls", if end.len() <= 8 { J::zvec(&reflection_class(end), false) } else { J::Null }));
                    d.push(("applied_ok", J::Bool(applied_ok)));
                }
                J::obj(d)
            })
            .collect();
        let out = J::obj(vec![
            ("u", J::zvec(&q, false)),
            ("answer", J::s(r.answer)),
            ("comps", J::Arr(comps)),
            ("seconds", J::Num(format!("{:.4}", dt))),
        ]);
        let mut lk = stdout.lock();
        writeln!(lk, "{}", out.dump(None)).unwrap();
        lk.flush().unwrap();
    }
    0
}
