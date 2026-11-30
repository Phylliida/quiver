"""Batch runner: two-test procedure at O+ with descent modes 0 / a / ab (rel=+1) and ab (rel=-1), plus the exact
decider (mutation_acyclic.decide) under a timeout. One forked process per instance, results appended as JSONL.

usage: runner.py IN.jsonl OUT.jsonl [workers] [decide_timeout] [cap_time]
"""
import sys, json, time, hashlib, signal, os, traceback
import multiprocessing as mpr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import accel_descent as AD
from accel_descent import M, SL


class Timeout(Exception): pass


def _alarm(sig, frm): raise Timeout()


def whash(W): return hashlib.md5(repr(W).encode()).hexdigest()[:12]


RUNS = [('0', 1), ('a', 1), ('ab', 1), ('ab', -1)]


def process(ins, decide_timeout=120, cap_time=120.0, plain_cap=200000, runs=RUNS, do_decide=True):
    B = ins['B']; n = len(B); res = dict(id=ins['id'], family=ins['family'], n=n, truth=ins.get('truth'))
    res['X'] = max(abs(x).bit_length() for r in B for x in r)
    t = time.time()
    try:
        sel = SL.select(B)
    except Exception as e:
        res['select_error'] = repr(e); sel = None
    res['select_s'] = round(time.time() - t, 3)
    if sel is not None:
        if sel.get('status') == 'nolambda': res['lam'] = 'nolambda'
        elif sel.get('type') != 'wild': res['lam'] = 'type=' + str(sel.get('type'))
        else:
            res['lam'] = sel['+']['status']
            if 'od' in sel['+']: res['order'] = list(sel['+']['od'].order)
    res['runs'] = {}
    if res.get('lam') == 'pass':
        od = sel['+']['od']
        res['XU'] = max(abs(x).bit_length() for r in od.U for x in r)
        for mode, rel in runs:
            key = '%s%+d' % (mode, rel)
            try:
                kw = dict(cap_time=cap_time if mode != '0' else min(cap_time, 60.0))
                if mode == '0': kw['cap_plain'] = plain_cap
                out, e = AD.descend(od, mode, rel, **kw)
                s = e.summary(); s['out'] = out; s['W'] = whash(e.W); res['runs'][key] = s
            except Exception as ex:
                res['runs'][key] = dict(out='ERROR', err=traceback.format_exc()[-600:])
    if 'U' in ins:                                   # braid-built: also descend at the built companion itself
        try:
            od = M.ExactOrder(B, tuple(range(n)))
            res['typeU'] = od.type
            if od.type == 'wild':
                res['lamU'] = 'pass' if SL.lam_pass(od, '+') else 'fail'
                res['orderU_is_Oplus'] = (res.get('order') == list(range(n)))
                for mode in ('0', 'a', 'ab'):
                    key = 'U%s+1' % mode
                    kw = dict(cap_time=cap_time if mode != '0' else min(cap_time, 60.0))
                    if mode == '0': kw['cap_plain'] = plain_cap
                    try:
                        out, e = AD.descend(od, mode, 1, **kw)
                        s = e.summary(); s['out'] = out; s['W'] = whash(e.W); res['runs'][key] = s
                    except Exception:
                        res['runs'][key] = dict(out='ERROR', err=traceback.format_exc()[-600:])
        except Exception:
            res['U_error'] = traceback.format_exc()[-600:]
    if do_decide:
        t = time.time(); signal.signal(signal.SIGALRM, _alarm); signal.alarm(decide_timeout)
        try:
            r = M.decide(B); res['decide'] = r.answer
        except Timeout: res['decide'] = 'TIMEOUT'
        except Exception as ex: res['decide'] = 'ERROR'; res['decide_err'] = repr(ex)[:300]
        finally: signal.alarm(0)
        res['decide_s'] = round(time.time() - t, 2)
    return res


def child(ins, conn, args):
    try: conn.send(process(ins, *args))
    except Exception: conn.send(dict(id=ins['id'], family=ins['family'], error=traceback.format_exc()[-800:]))
    conn.close()


def main():
    inp, outp = sys.argv[1], sys.argv[2]
    workers = int(sys.argv[3]) if len(sys.argv) > 3 else 32
    dto = int(sys.argv[4]) if len(sys.argv) > 4 else 120
    cap = float(sys.argv[5]) if len(sys.argv) > 5 else 120.0
    hard = dto + 4 * cap + 300
    done = set()
    if os.path.exists(outp):
        for l in open(outp):
            try: done.add(json.loads(l)['id'])
            except Exception: pass
    todo = [json.loads(l) for l in open(inp)]
    todo = [i for i in todo if i['id'] not in done]
    ctx = mpr.get_context('fork'); running = []; fo = open(outp, 'a')
    while todo or running:
        while todo and len(running) < workers:
            ins = todo.pop(0); a, b = ctx.Pipe(False)
            p = ctx.Process(target=child, args=(ins, b, (dto, cap))); p.start(); b.close()
            running.append((p, a, time.time(), ins))
        still = []
        for p, a, t0, ins in running:
            if a.poll():
                try: r = a.recv()
                except EOFError: r = dict(id=ins['id'], family=ins['family'], error='EOF')
                fo.write(json.dumps(r) + '\n'); fo.flush(); p.join(); a.close()
            elif not p.is_alive():
                fo.write(json.dumps(dict(id=ins['id'], family=ins['family'], error='died')) + '\n'); fo.flush()
            elif time.time() - t0 > hard:
                p.kill(); p.join()
                fo.write(json.dumps(dict(id=ins['id'], family=ins['family'], error='killed')) + '\n'); fo.flush()
            else: still.append((p, a, t0, ins))
        running = still
        time.sleep(0.05)
    fo.close()


if __name__ == '__main__':
    main()
