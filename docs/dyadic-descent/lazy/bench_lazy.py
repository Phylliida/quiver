"""Small warm-cache microbenchmark on reproducible generated positives."""
from pathlib import Path
import sys
from time import perf_counter
from statistics import median
sys.path.insert(0,str(Path(__file__).resolve().parent))
from check_lazy import corpus,original,dy,ld


def main():
    groups={'all':[], 'old repeated':[]}
    for B in corpus():
        if dy._extension_succeeds(B):continue
        groups['all'].append(B)
        if sum(original(B)[:-1]):groups['old repeated'].append(B)
    funcs={'v3 restart':dy.decide,
           'v3 resume':lambda B:ld.decide(B,method='adaptive'),
           'v5 lazy':ld.decide}
    for group,inputs in groups.items():
        print(group,len(inputs))
        def run(fn):
            start=perf_counter()
            for B in inputs:
                if not fn(B):raise AssertionError(B)
            return perf_counter()-start
        for f in funcs.values():run(f)
        stats={name:[] for name in funcs}
        names=list(funcs)
        for i in range(5):
            names=names[1:]+names[:1]
            for key in names:stats[key].append(run(funcs[key]))
        for key,s in stats.items():print(f'  {key}: median {median(s)*1e3:.1f} ms per batch')

if __name__=='__main__':main()
