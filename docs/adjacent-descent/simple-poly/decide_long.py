"""Run mutation_acyclic.decide with a long timeout on instances (one forked process each). usage: decide_long.py IN OUT workers timeout"""
import sys, json, time, os, multiprocessing as mpr
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M
def child(ins, conn):
    t = time.time(); r = M.decide(ins['B']); conn.send(dict(id=ins['id'], decide=r.answer, s=round(time.time() - t, 1)))
inp, outp, W, TO = sys.argv[1], sys.argv[2], int(sys.argv[3]), float(sys.argv[4])
todo = [json.loads(l) for l in open(inp)]; run = []; fo = open(outp, 'w'); ctx = mpr.get_context('fork')
while todo or run:
    while todo and len(run) < W:
        ins = todo.pop(0); a, b = ctx.Pipe(False); p = ctx.Process(target=child, args=(ins, b)); p.start(); run.append((p, a, time.time(), ins))
    keep = []
    for p, a, t0, ins in run:
        if a.poll(): fo.write(json.dumps(a.recv()) + '\n'); fo.flush(); p.join()
        elif time.time() - t0 > TO: p.kill(); p.join(); fo.write(json.dumps(dict(id=ins['id'], decide='TIMEOUT', s=TO)) + '\n'); fo.flush()
        elif not p.is_alive(): fo.write(json.dumps(dict(id=ins['id'], decide='died')) + '\n'); fo.flush()
        else: keep.append((p, a, t0, ins))
    run = keep; time.sleep(0.2)
