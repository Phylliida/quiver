import sys,collections,re
cats = [
 ('A core/comp/cost/exact-arith (G)', r'^(Basic|ConnMut|DecideComp|DecideP|DecideTop|DecideConn|DecideFinal|Glue|Boxes|LinAlg\..*|ListPoly|Exact.*|Liouville.*|Adj(Eigen|Bounds|Eval)|DominantLimit|PerronFrobenius|OracleData|DecideCost|Sizes|Bounds|Trace|MatArr|Axioms\..*)$'),
 ('B roots/Weyl/Kac/NZ (S)', r'^(Roots|Reflections|Weyl|Kac|Coxeter|CoxInv|CoxConj|CoxeterPow|ProjRoots|DualRoots|Seeds|GMat|NZ|FuKeller|ClusterAlg|IgusaSchiffler|ClusterDegree)$'),
 ('C Speyer-Thomas + certificates (L)', r'^(ST\..*|Certificate|Derived)$'),
 ('D UNIT branch (S/L)', r'^(Unit.*|SmallFinite|MakeSource|GripExists|Arbor|SmallSeed)$'),
 ('E Theorem P / SELECT (S, NT thm)', r'^(ProperOrders|SevenCycles|Wiggle|FlipMoves|SeedOrder|AnyClass|WindingOrder|Swap|Select.*|PerronFlip|NegPattern|ArrowIneq|LeftEnd|SlopeRef.*)$'),
 ('F spectral / Perron / wildness (S)', r'^(Spectral.*|Ringel.*|BipartiteSpec|Perron|PerronLimit|WildPSD|WildDeg|Lorentz)$'),
 ('G chambers/descent/caps theory (S)', r'^(Functional|Slices|GenSection|GenPSet|Q1Axis|StdChamber|Intermediate|NoStuck|Transport|Genericity|Descent|DescentT|DescentSeed|Moves|Transjective|TheoremB.*|TauShift|Comb\..*|Psi.*|KBound|NuBound|NuTransport|Gstar|Gset|Certexists|AdjDescent\..*|Rays|Grid|AxisFacts.*|ReflClass|SmallWild|WildSmall|Walk|WalkT|TheoremM|Depth|SignStable|PrefixFrame)$'),
 ('H certificate stage (S)', r'^(TheoremA|Checker|CheckRoot|CertStage|DecideWildCert)$'),
 ('I ACCEL-R/UG/root test/affine (S/N)', r'^(Accel.*|UG.*|RootTest.*|Affine\..*|CapsClosed|Lin28\..*|LinN\..*)$'),
 ('J wild decider assembly + cost (G/S)', r'^(DecideWild.*|SeedRun|UserImpl\..*|DecideExp|E2E\..*)$'),
]
sec=None; out=collections.OrderedDict()
for l in open(sys.argv[1]):
  if l.startswith('ROOT'):
    sec=l.split()[1]; out[sec]=collections.Counter(); miss=out[sec]; continue
  ln,c,m=l.split(); m=m.replace('QuiverMutation.','')
  for name,rx in cats:
    if re.match(rx,m): out[sec][name]+=int(ln); break
  else: out[sec]['?? '+m]+=int(ln)
for sec,cnt in out.items():
  print(sec, sum(cnt.values()))
  for k,v in sorted(cnt.items(), key=lambda x:-x[1]): print(f'   {v:6d} {k}')
