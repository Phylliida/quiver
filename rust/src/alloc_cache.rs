//! Global allocator for the static (musl) build and the WebAssembly module: the pure-Rust dlmalloc with size-class
//! free lists in front of it (blocks up to 64 KiB are recycled, never returned). musl's malloc made this
//! allocation-heavy big-integer code 1.8x slower; with this cache the static binary is as fast as the glibc build.

use std::alloc::{GlobalAlloc, Layout};
use std::sync::atomic::{AtomicBool, Ordering};

const NCLASS: usize = 16 + 9; // 16..256 step 16, then 512 .. 65536
const MAXC: usize = 65536;
static DL: dlmalloc::GlobalDlmalloc = dlmalloc::GlobalDlmalloc;
static LOCK: AtomicBool = AtomicBool::new(false);
static mut LISTS: [usize; NCLASS] = [0; NCLASS];

#[inline]
fn class(size: usize) -> usize {
    if size <= 256 {
        (size.max(1) + 15) / 16 - 1
    } else {
        // 512 -> 16, 1024 -> 17, ...
        16 + (usize::BITS - (size - 1).leading_zeros()) as usize - 9
    }
}
#[inline]
fn class_size(c: usize) -> usize {
    if c < 16 {
        (c + 1) * 16
    } else {
        1 << (c - 16 + 9)
    }
}
#[inline]
fn lock() {
    while LOCK.compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed).is_err() {
        std::hint::spin_loop();
    }
}
#[inline]
fn unlock() {
    LOCK.store(false, Ordering::Release);
}

pub struct Cache;
unsafe impl GlobalAlloc for Cache {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        if l.align() > 16 || l.size() > MAXC {
            return DL.alloc(l);
        }
        let c = class(l.size());
        lock();
        let p = LISTS[c];
        if p != 0 {
            LISTS[c] = *(p as *const usize);
            unlock();
            return p as *mut u8;
        }
        unlock();
        DL.alloc(Layout::from_size_align_unchecked(class_size(c), 16))
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        if l.align() > 16 || l.size() > MAXC {
            return DL.dealloc(p, l);
        }
        let c = class(l.size());
        lock();
        *(p as *mut usize) = LISTS[c];
        LISTS[c] = p as usize;
        unlock();
    }
    unsafe fn realloc(&self, p: *mut u8, l: Layout, new_size: usize) -> *mut u8 {
        if l.align() <= 16 && l.size() <= MAXC && new_size <= MAXC && class(new_size) == class(l.size()) {
            return p;
        }
        let nl = Layout::from_size_align_unchecked(new_size, l.align());
        let q = self.alloc(nl);
        if !q.is_null() {
            std::ptr::copy_nonoverlapping(p, q, l.size().min(new_size));
            self.dealloc(p, l);
        }
        q
    }
}
