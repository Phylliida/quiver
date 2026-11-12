"""T1: test the unforking chain on random forks.
Checks (for every chain F_0 -> ... -> F_t):
  (a) point of return unique (Warkentin Lemma 2.3e);
  (b) every step except the last: entrywise |b| non-increasing, >= 1 strict (proof of Warkentin Lemma 2.5),
      W drop >= 2*(#in-nbrs * #out-nbrs of the mutated vertex in the new quiver) >= 2(n-2);
  (c) chain length t <= 1 + (W(F_0) - n(n-1)) / (2(n-2));
  (d) statistics of the last step (W change into the forkless part), and of status (nonfork / center).
usage: python3 t1_unfork.py N_PER_n seed"""
import sys, random
from fk import *

def gen_fork(n, rng):
    # random quiver with small entries, then random walk until fork, then fork-preserving steps
    while True:
        q = tuple(rng.randint(-3, 3) for _ in range(n * (n - 1) // 2))
        L = rng.randint(1, 40)
        last = None
        for _ in range(L):
            k = rng.randrange(n)
            if k == last:
                continue
            q2 = mutate(q, k, n)
            if M(q2) > 10 ** 12:
                break
            q, last = q2, k
        r = por(q, n)
        if r is None:
            continue
        # extra fork-preserving steps (never at the point of return)
        for _ in range(rng.randint(0, 6)):
            k = rng.randrange(n)
            if k == r:
                continue
            q = mutate(q, k, n)
            r = por(q, n)
            assert r == k
        if M(q) < 10 ** 30:
            return q

def main():
    N = int(sys.argv[1]); seed = int(sys.argv[2])
    rng = random.Random(seed)
    for n in (3, 4, 5, 6):
        stats = dict(chains=0, center=0, nonfork=0, maxt=0, viol=0, ratio=0.0, last_up=0, last_down=0, maxlastup=0)
        for _ in range(N):
            q = gen_fork(n, rng)
            assert len(fork_points(q, n)) == 1
            F = [q]
            r = por(q, n)
            rs = [r]
            status = None
            while True:
                q2 = mutate(F[-1], rs[-1], n)
                assert len(fork_points(q2, n)) <= 1
                r2 = por(q2, n)
                if r2 == rs[-1]:
                    status = 'center'
                    break
                F.append(q2)
                if r2 is None:
                    status = 'nonfork'
                    break
                rs.append(r2)
            stats['chains'] += 1
            stats[status] += 1
            t = len(F) - 1  # number of mutations performed
            # (b) for steps s -> s+1 where F_{s+1} is a fork
            nf = len(F) if status == 'center' else len(F) - 1  # forks are F[0..nf-1]
            for s in range(nf - 1):
                a, b = F[s], F[s + 1]
                if not all(abs(y) <= abs(x) for x, y in zip(a, b)) or a == b:
                    stats['viol'] += 1
                k = rs[s]  # mutated vertex; in b it is NOT the por; Lemma 2.5 applied to b at k gives a
                A = mat(b, n)
                nin = sum(1 for i in range(n) if A[i][k] > 0); nout = sum(1 for j in range(n) if A[k][j] > 0)
                if W(a) - W(b) < 2 * nin * nout or nin * nout < n - 2:
                    stats['viol'] += 1
            bound = 1 + (W(F[0]) - n * (n - 1)) / (2 * (n - 2))
            if t > bound:
                stats['viol'] += 1
            stats['maxt'] = max(stats['maxt'], t)
            stats['ratio'] = max(stats['ratio'], t / bound)
            if status == 'nonfork':
                d = W(F[-1]) - W(F[-2])
                if d > 0:
                    stats['last_up'] += 1
                    stats['maxlastup'] = max(stats['maxlastup'], d)
                else:
                    stats['last_down'] += 1
        print('n', n, stats, flush=True)

main()
