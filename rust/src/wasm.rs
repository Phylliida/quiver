//! WebAssembly API (wasm-bindgen). All results are returned as JSON text in the same shape as the JavaScript solver
//! (js/mutationAcyclic.js) gives to the page: `result` is MutationAcyclic.toPlain(decide(B)) and `paths` is
//! MutationAcyclic.toPlain(MutationAcyclic.pathsOf(result, n)); big integers are decimal strings.

use crate::json::{parse_int_tree, tree_to_mat, J};
use crate::*;
use wasm_bindgen::prelude::*;

/// Decide mutation-acyclicity of B, given as JSON text (rows of integers or decimal strings).
/// `orders`: "auto" (default; also for ""), "all" or "proper". `progress`: optional JS function
/// (component, components, done, total, unit): with "all"/"proper" called before each linear order is tried
/// (unit "linear order"); with "auto" after each round of the descent scheduler (done = tasks finished or dropped,
/// unit "descent task").
/// Returns JSON text: {"result": ..., "paths": ..., "engine": "wasm"} or {"error": message}.
#[wasm_bindgen]
pub fn decide_json(b_json: &str, orders: &str, progress: Option<js_sys::Function>) -> String {
    let b = match parse_int_tree(b_json).and_then(|t| tree_to_mat(&t)) {
        Ok(b) => b,
        Err(e) => return J::obj(vec![("error", J::s(&format!("bad matrix: {}", e)))]).dump(None),
    };
    let ord = match orders {
        "" | "auto" => Orders::Auto,
        "all" => Orders::All,
        "proper" => Orders::Proper,
        _ => return J::obj(vec![("error", J::s("orders must be 'auto', 'all' or 'proper'"))]).dump(None),
    };
    let mut cb = |ci: usize, nc: usize, oi: usize, no: usize, unit: &str| {
        if let Some(f) = &progress {
            let args = js_sys::Array::of5(
                &JsValue::from(ci as u32),
                &JsValue::from(nc as u32),
                &JsValue::from(oi as u32),
                &JsValue::from(no as u32),
                &JsValue::from_str(unit),
            );
            let _ = f.apply(&JsValue::NULL, &args);
        }
    };
    let n = b.len();
    match decide(&b, &ord, true, Some(&mut cb)) {
        Ok(r) => J::obj(vec![("result", r.to_json(true)), ("paths", r.paths_json(n, true)), ("engine", J::s("wasm"))])
            .dump(None),
        Err(e) => J::obj(vec![("error", J::s(&e))]).dump(None),
    }
}

/// Human-readable report (same layout as the command line) for B given as JSON text.
#[wasm_bindgen]
pub fn report_text(b_json: &str) -> String {
    match parse_int_tree(b_json).and_then(|t| tree_to_mat(&t)) {
        Ok(b) => match decide(&b, &Orders::Auto, true, None) {
            Ok(r) => report(&b, &r),
            Err(e) => format!("error: {}", e),
        },
        Err(e) => format!("bad matrix: {}", e),
    }
}

/// Run the self-test with the default mode 'auto' (output goes nowhere; returns true when all checks pass).
#[wasm_bindgen]
pub fn selftest_ok() -> bool {
    selftest(false, &Orders::Auto)
}

/// Test knobs (tests/run_wasm.js): `skip` as the native MA_AUTO_SKIP (e.g. "vortex,sub3,comb"), `late` as
/// MA_AUTO_LATE (negative: the default 4000). Not used by the page.
#[wasm_bindgen]
pub fn set_test_knobs(skip: &str, late: i32) {
    crate::auto::set_test_knobs(skip, if late < 0 { None } else { Some(late as u64) });
}

#[wasm_bindgen]
pub fn engine_version() -> String {
    format!("mutation-acyclic {} (Rust/WebAssembly)", env!("CARGO_PKG_VERSION"))
}
