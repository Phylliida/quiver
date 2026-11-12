//! Optional phase timers (native only, enabled by the environment variable MA_PROF=1). Display only.

#[cfg(not(target_arch = "wasm32"))]
mod imp {
    use std::cell::RefCell;
    use std::time::Instant;
    thread_local! {
        static ON: bool = std::env::var("MA_PROF").map(|v| v == "1").unwrap_or(false);
        static ACC: RefCell<Vec<(&'static str, f64, u64)>> = RefCell::new(vec![]);
    }
    pub struct Timer(Option<(&'static str, Instant)>);
    pub fn timer(name: &'static str) -> Timer {
        if ON.with(|o| *o) { Timer(Some((name, Instant::now()))) } else { Timer(None) }
    }
    impl Drop for Timer {
        fn drop(&mut self) {
            if let Some((name, t)) = self.0.take() {
                let dt = t.elapsed().as_secs_f64();
                ACC.with(|a| {
                    let mut a = a.borrow_mut();
                    match a.iter_mut().find(|x| x.0 == name) {
                        Some(x) => { x.1 += dt; x.2 += 1; }
                        None => a.push((name, dt, 1)),
                    }
                });
            }
        }
    }
    pub fn count(name: &'static str, k: u64) {
        if ON.with(|o| *o) {
            ACC.with(|a| {
                let mut a = a.borrow_mut();
                match a.iter_mut().find(|x| x.0 == name) {
                    Some(x) => { x.2 += k; }
                    None => a.push((name, 0.0, k)),
                }
            });
        }
    }
    pub fn dump_tag(tag: &str) {
        if ON.with(|o| *o) && std::env::var("MA_PROF_ORDERS").is_ok() {
            eprintln!("prof --- {}", tag);
            dump();
        }
    }
    pub fn dump() {
        if ON.with(|o| *o) {
            ACC.with(|a| {
                for (n, t, c) in a.borrow().iter() {
                    eprintln!("prof {:<24} {:10.3} s {:12} calls", n, t, c);
                }
            });
        }
    }
}

#[cfg(target_arch = "wasm32")]
mod imp {
    pub struct Timer;
    pub fn timer(_name: &'static str) -> Timer { Timer }
    pub fn count(_name: &'static str, _k: u64) {}
    pub fn dump_tag(tag: &str) {
        if ON.with(|o| *o) && std::env::var("MA_PROF_ORDERS").is_ok() {
            eprintln!("prof --- {}", tag);
            dump();
        }
    }
    pub fn dump() {}
    pub fn dump_tag(_tag: &str) {}
}

pub use imp::*;
