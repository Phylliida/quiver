# BBH journal

## Goal
Formalize Beineke–Brüstle–Hille (math/0612213, Algebr. Represent. Theory 14 (2011)) for skew `B : Mat 3`:
1. Markov constant C = a²+b²+c²−abc invariant under cyclic-preserving mutation; weight-change rule (c ↦ ab − c).
2. Thm 1.2 (1)⇔(2): mutation-cyclic iff cyclic with all weights ≥ 2 and C ≤ 4 (both directions).
3. Other main results: Thm 1.1/1.2 list forms (C=0 orbit of (3,3,3), C=4 orbit of (2,x,x)), Lemma 2.1, Lemma 3.3,
   Lemma 5.2, Cor 1.3 (2) (only finite cyclic orbit is (2,2,2)), Thm 1.2(5) unique minimal representative.
Lean dir `lean/QuiverMutation/BBH/`. Standard axioms only.

## Current state
- 2026-12-07: DONE. 9 files in lean/QuiverMutation/BBH/ (2674 lines), `lake build QuiverMutation.BBH.CheckAxioms`
  succeeds (builds all), 35 headline theorems all [propext, Classical.choice, Quot.sound]. No sorry/axiom.
- Covered: Thm 1.1 (1)<->(2)<->(3)<->(4); Thm 1.2 (1)<->(2)<->(3)<->(4)<->(5) (+ any skew B : Mat 3);
  Cor 1.3 (1),(2); Lemma 2.1 a-f; Lemma 3.1 (triples + quiver mutation rule); Lemma 3.2 (Coxeter charpoly,
  eigenvalue dichotomy); Lemma 3.3 a,b; Lemma 5.2 a,b,c; Cor 5.3; C=4 has infinitely many orbits;
  §2 bridge (cluster-acyclic <-> orbit has nonpositive entry); Appendix computation C(t+rs,s,r)=r²+s²+t²+rst.
- NOT done: §4 (Lemma 4.1, Thm 4.2: real geometry of V(C), components, singularities); Thm 5.1 (real
  fundamental domain / orbit closures over ℝ; only its integral case = exists_inF_of_inST + inF_unique);
  Appendix Hochschild-cohomology theorem (only the Markov computation).
- Reading choices: Thm 1.2(5) uses F of §5 (z' >= 2). Literal reading without z'>=2 differs on
  cluster-acyclic triples: Γ̄(5,5,25) contains both (0,-5,-5) and (5,-5,-25), each sorted with y'z'-x'>=x'.
- Erratum: §1 identity m+(x, m-(x,y)) = y is false in general ((x,y)=(10,3): m+ ≈ 37.46, m- gives 3);
  holds iff 2y >= x·m-(x,y). Not used by any theorem.

## Plan
Math (all elementary, Vieta):
- `cycQ x y z := !![0,x,-z; -x,0,y; z,-y,0]` (x arrows 0->1, y arrows 1->2, z arrows 2->0; paper's 1->2->3->1).
  Every skew Mat 3 equals `cycQ (B 0 1) (B 1 2) (B 2 0)`. `SignedTri a b c B := B = cycQ a b c ∨ B = cycQ (-a)(-b)(-c)`.
- Mutation rule (no relabel needed): SignedTri a b c B, a,c>0 => SignedTri a (ac-b) c (mutate 0 B);
  vertex 1 changes c -> ab-c (needs a,b>0); vertex 2 changes a -> bc-a (needs b,c>0). Orientation flips.
- `isAcyclic_cycQ_iff`: IsAcyclic (cycQ a b c) <-> ¬(all >0 ∨ all <0)  (brute force over sign patterns / perms).
- Key identity: (z-2)(xy-z-2) = (x-y)^2 + 4 - C(x,y,z). Hence S := {x,y,z>=2, C<=4} closed under z->xy-z.
  => (<=) of Thm 1.2: S-triangle never acyclic.
- Identity (x-2)(yz-x-2) = (y-z)^2+4-C: if x = max, y,z>=2, yz>=2x then C<=4 (Lemma 3.3).
  => descent (=>): a = max weight; min<=1 => bc-a<=0 (acyclic); C>4 => 0<bc-a<a or <=0; induct on a+b+c.
  WLOG a max via rotation relabel (relabel rot (cycQ a b c) = cycQ b c a).
- Γ̄-orbit on ℤ³: ReflTransGen of generators mu1,mu2,mu3 (paper §2) + swaps (12),(23). Symmetric.
  Lemma 3.1 (C invariant), S invariant. F := x>=y>=z>=2 ∧ yz-x>=x (paper §5). F ⊆ S.
- Lemma 5.2: F_ℤ => C=4 (iff z=2, then x=y) or C=0 (iff (3,3,3)) or C<0. Proof: C <= y²(2-z)+z² <= z²(3-z).
- Uniqueness of F-rep (Thm 1.2(5)): in S at most one mu strictly decreases (no M3: two decreases => z²<4).
  Greedy descent relation is deterministic; terminal reached is invariant (up to perm) under generators.
- Thm 1.2(3): C<0 or (C=0 ∧ orbit(3,3,3)) or (C=4 ∧ orbit(2,u,u)).  Thm 1.1(3): list for min<2, C<=4.
- Lemma 2.1 (a,c,d,e,f); f via (5,4,3): along a reduced word sum strictly increases.
- Cor 1.3(2): only finite cyclic orbit is (2,2,2) (mutating min strictly increases max otherwise).
- (4): m± with Real.sqrt: C-4 = (z-m+)(z-m-).
- Optional: Cor 1.3(1), Cor 5.3 (finitely many orbits for C≠4), infinitely many orbits at C=4.
Files: BBH/Basic.lean (cycQ, mutation rules, acyclic iff), BBH/Classify.lean (Thm 1.1/1.2 (1)(2)(3), skew B),
  BBH/Orbit.lean (Γ̄, Lemmas 2.1/3.1/3.3/5.2, Thm 1.2(3)(5), Cor 1.3(2)), BBH/Roots.lean (m±), BBH/CheckAxioms.lean.

## Log
- 2026-12-07 start.
- Basic.lean built (fix: simp only [neg_neg] before pos rewrites; `first | (exfalso; apply h; omega)`).
- Classify.lean built (Thm 1.2/1.1 main equivalences).
- Orbit.lean built. Notes: omega fails on goals with Prod/True leftovers; use ext+linarith.
- Theorems.lean built.
- Roots.lean built; CheckAxioms OK.
- Extra.lean built (brute-force interval_cases on 3 vars timed out; replaced by entry_bound lemmas on 2 vars).
- Finite.lean built (needed (t := ...) explicit for lemmas stated with t.1*t.2.1*t.2.2: unifier whnf timeout).
- Coxeter.lean built (coxeterPhi noncomputable because of ⁻¹; C_sub named args a b).
- 2026-12-07 final: CheckAxioms (35 thms) OK; Classify +bbh_appendix_markov; report sent.
