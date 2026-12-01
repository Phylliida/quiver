# Prover prompt: a Collatz group with at most six relators

## Goal
Find a finitely presented group U = ⟨X | R⟩ with **|R| ≤ 6**, together with an explicit computable family of words
u_n (n ≥ 1) over X, such that

  u_n = 1 in U  ⟺  the Collatz trajectory of n reaches 1,

where collatz(n) = n/2 for n even and 3n + 1 for n odd. (The shortcut map T(n) = n/2 or (3n+1)/2 is fine too.) Give
a complete proof of both directions.

## Why it matters
- We have a verified pipeline (Lean, standard axioms): a group with r relators gives a mutation-equivalence instance
  on **4(r + 6) + 2** vertices.
- So r = 7 gives 54 (current Collatz group), **r = 6 gives 50**, r = 5 gives 46, and r = 4 gives 42.
- The number of generators and the lengths of the relators **do not** affect the vertex count; only |R| does. Use as
  many generators and as long relators as you like.

## Requirements on the proof
- The reverse direction must be elementary enough to formalize: Britton's lemma for HNN extensions (or normal forms
  for amalgams) over free groups with explicitly given finitely generated associated subgroups, plus explicit
  computations. No appeal to Higman embedding, small cancellation theory beyond C′(1/6) with explicit pieces, or
  existence statements.
- The forward direction must give an explicit derivation of u_n from the relators along the trajectory.

## The current seven-relator group (for reference)
Generators a, b, t, s, c; b_n := aⁿ b a⁻ⁿ.
1. t⁻¹ a² t = a
2. t⁻¹ b t = b

   (so t⁻¹ b_{2k} t = b_k)
3. s⁻¹ a² s = a⁶
4. s⁻¹ b_1 s = b_4

   (so s⁻¹ b_{2k+1} s = b_{6k+4})
5. [c, t] = 1
6. [c, s] = 1
7. [c, b_1] = 1

Here u_n = [c, b_n]. G_C := ⟨a, b, t, s | 1–4⟩ is a double HNN extension of F(a, b). The element b_n lies in
H := ⟨t, s, b_1⟩ iff n reaches 1, and [c, b_n] = 1 iff b_n ∈ H (Britton for the HNN with letter c over H).

## Known barriers (please do not repeat these)
1. **Homology bound for this particular group.** H₁(U) = ℤ⁴ (b, t, s, c), and H₂(U) has rank 6: rank 3 from the two
   HNN letters (kernel of H₁(A_t) ⊕ H₁(A_s) → H₁(F)) and rank 3 from the c-extension. So any presentation of *this*
   group needs r − d ≥ 2, i.e. six relators only with four generators. A genuinely different group is needed (or a
   proof that U has a four-generator presentation).
2. **c cannot be a base element.** Taking c := b (so relator 2 doubles as [c, t]) forces [b, s] = 1. That extends s
   to even indices (2k ↦ 6k), and the resulting move graph is no longer functional, so the "iff" becomes an open
   problem. Taking b_1 := c makes [c, s] = 1 contradict relator 4.
3. **One stable letter over F(a, b) can't do both branches.** The two branches have different slopes (1/2 and 3/2)
   on the a-exponent, so φ(a²) can't be consistent. A BS(1,3) element p with p a p⁻¹ = a³ in the base restores
   consistency but costs the relator back (still 7).
4. **The marker can't lie in ⟨t, s⟩.** b_1 commutes with s t² (since 1 → 4 → 2 → 1) but isn't in ⟨t, s⟩.
5. **Retractions are impossible.** A retraction G_C → H would make Collatz reachability decidable relative to the
   (decidable) word problem of G_C.
6. **Packing relators.** Gluing two relators into one (e.g. R₁ y R₂ y⁻¹ with a new letter y) does not impose both.
   Ren's three-relator packing works but requires a perfect, centrally closed two-generator input with exactly 84
   rows, which is far too large a detour.

## Deliverable
The presentation, the words u_n, both directions of the proof, and (if possible) a short computer check of the
forward derivation for n ≤ 30 and of the normal-form argument on a few non-trivial examples.
