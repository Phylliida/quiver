import QuiverMutation.COQ.NevilleStep
import QuiverMutation.ProperOrders

/-!
# Neville's theorem: mutation-acyclic quivers are totally proper

[Ne] S. Neville, *Mutation-acyclic quivers are totally proper*, arXiv:2409.17832.
[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604.

* **`neville_thm_1_1`** ([Ne, Thm 1.1]): every mutation-acyclic quiver is totally proper.
* **`neville_totallyProper_iff`**: for a mutation-acyclic quiver `B`, the COQ `(B, o)` is totally
  proper iff `o ∈ Λ(B)`, i.e. every chordless cycle has winding number `1`, `-1` or `0` according
  as it is forward oriented, backward oriented or neither.
* **`neville_rem_1_2`** ([Ne, Rem 1.2], [FN, Conj 15.9]): an acyclic quiver with the cyclic ordering
  obtained by closing up a linear ordering compatible with its arrows is totally proper.
* **`neville_thm_4_4`** ([Ne, Thm 4.4]): in a mutation-acyclic quiver the subquivers supported on
  `Out(v)` and on `In(v)` are acyclic (proved here for every quiver with `Λ(B) ≠ ∅`).

Proof of the main theorem. Write `B` as a seed of an acyclic `Q₀` (`exists_acyclic_seed`); Seven's
matrix `A_t` gives the cochain `edgeT B A_t`. Orders `o` with `η_o - edgeT B A_t` a coboundary form
`Λ(B)` (`cntA_chordless`). Wiggles keep this property, and so do proper mutations
(`isPotA_step`, with Seven's mutation rule for `A_t` and the red/green rule). Orders of `Λ` are
proper (`isProperCOQ_of_inLambda`). Neville's proof uses DWZ sign-coherence and Seven's theorems;
here these enter through the library's seed orders (`seedOrder`, from the formalized Speyer–Thomas
theorem) and `cntA_chordless`.
-/

namespace QuiverMutation.COQ

open Matrix QuiverMutation

variable {n : ℕ}

/-- `(B, o)` is a linear order of a seed of the acyclic `Q₀` whose wrap cochain differs from Seven's
cochain by a coboundary. -/
def SeedPot (Q0 B : Mat n) (o : Equiv.Perm (Fin n)) : Prop :=
  ∃ (ks : List (Fin n)) (π : Equiv.Perm (Fin n)) (g : Fin n → ℤ),
    mutateSeq ks Q0 = relabel π B ∧
      IsPotA B (fun x y => aT Q0 ks (π.symm x) (π.symm y)) o g

lemma seedB_eq {Q0 B : Mat n} {ks : List (Fin n)} {π : Equiv.Perm (Fin n)}
    (hks : mutateSeq ks Q0 = relabel π B) (x y : Fin n) :
    (seedOf Q0 ks).B (π.symm x) (π.symm y) = B x y := by
  rw [seedOf_B, hks]; simp

/-- Wiggles and rotations keep `SeedPot`. -/
lemma isPotA_of_wMove {B : Mat n} (hB : IsSkew B) {A : Fin n → Fin n → ℤ} {o o2 : Equiv.Perm (Fin n)}
    {g : Fin n → ℤ} (hg : IsPotA B A o g) (h : WMove B o o2) : ∃ g2, IsPotA B A o2 g2 := by
  obtain ⟨h, hh⟩ := isPot_of_wMove hB h
  exact ⟨g + h, fun v w hvw => by
    have a := hg v w hvw; have b := hh v w hvw; simp only [Pi.add_apply]; linarith⟩

/-- A proper mutation keeps `SeedPot` (`isPotA_step` at the seed). -/
lemma seedPot_mutation {Q0 : Mat n} (hskew : IsSkew Q0) (hup : UpperLabelled Q0) {B : Mat n}
    (hB : IsSkew B) {o : Equiv.Perm (Fin n)} (h : SeedPot Q0 B o) {k : Fin n}
    (hk : IsLinProperAt B o k) : SeedPot Q0 (mutate k B) (moveLast o k) := by
  classical
  obtain ⟨ks, π, g, hks, hg⟩ := h
  set ks0 := π.symm k
  have hks' : mutateSeq (ks ++ [ks0]) Q0 = relabel π (mutate k B) := by
    rw [mutateSeq_append, hks]
    have := relabel_mutate π ks0 B
    simp only [ks0, Equiv.apply_symm_apply] at this
    show mutate ks0 (relabel π B) = _
    rw [this]
  have hBe := seedB_eq hks
  have hneq : ∀ {x y : Fin n}, x ≠ y → π.symm x ≠ π.symm y := fun h e => h (π.symm.injective e)
  have hm : ∀ q, mcoef (seedOf Q0 ks) ks0 (π.symm q) =
      mc (Nonneg ((seedOf Q0 ks).cvec ks0)) B k q := by
    intro q; unfold mcoef mc; rw [show ks0 = π.symm k from rfl, hBe]
  obtain ⟨g', hg'⟩ := isPotA_step (A := fun x y => aT Q0 ks (π.symm x) (π.symm y))
    (A' := fun x y => aT Q0 (ks ++ [ks0]) (π.symm x) (π.symm y)) hB
    (Nonneg ((seedOf Q0 ks).cvec ks0))
    (fun x y => aT_symm hskew hup ks _ _) (fun x y => aT_symm hskew hup _ _ _)
    (fun x y hxy => by
      show |aT Q0 ks (π.symm x) (π.symm y)| = |B x y|
      rw [aT_abs hskew hup ks (hneq hxy), hBe])
    (fun p q hp hq => by
      show aT Q0 (ks ++ [ks0]) (π.symm p) (π.symm q) = _
      rw [aT_mutate hskew hup ks ks0 (hneq hp) (hneq hq), hm, hm])
    (fun q hq => by
      show aT Q0 (ks ++ [ks0]) (π.symm k) (π.symm q) = _
      rw [aT_mutate_k hskew hup ks ks0 (hneq hq), hm])
    (fun hgr q hq => green_out hskew hup ks hgr (by rw [hBe]; exact hq))
    (fun hrd p hp => red_in hskew hup ks hrd (by rw [hBe]; exact hp))
    hg hk
  exact ⟨ks ++ [ks0], π, g', hks', hg'⟩

lemma seedPot_of_pmStep {Q0 : Mat n} (hskew : IsSkew Q0) (hup : UpperLabelled Q0)
    {p q : Mat n × Equiv.Perm (Fin n)} (hp : IsSkew p.1) (h : SeedPot Q0 p.1 p.2) (hs : PMStep p q) :
    SeedPot Q0 q.1 q.2 := by
  cases hs with
  | mutation B o k hk => exact seedPot_mutation hskew hup hp h hk
  | wig B o o' hm =>
    obtain ⟨ks, π, g, hks, hg⟩ := h
    obtain ⟨g2, hg2⟩ := isPotA_of_wMove hp hg hm
    exact ⟨ks, π, g2, hks, hg2⟩

lemma seedPot_of_pmClass {Q0 : Mat n} (hskew : IsSkew Q0) (hup : UpperLabelled Q0)
    {p q : Mat n × Equiv.Perm (Fin n)} (hp : IsSkew p.1) (h : SeedPot Q0 p.1 p.2) (hs : PMClass p q) :
    SeedPot Q0 q.1 q.2 := by
  induction hs with
  | refl => exact h
  | tail hpq hst ih => exact seedPot_of_pmStep hskew hup (PMClass.isSkew hp hpq) ih hst

/-- `SeedPot` orders lie in `Λ` (`cntA_chordless`). -/
lemma inLambda_of_seedPot {Q0 : Mat n} (hskew : IsSkew Q0) (hup : UpperLabelled Q0) {B : Mat n}
    {o : Equiv.Perm (Fin n)} (h : SeedPot Q0 B o) : InLambda B o := by
  obtain ⟨ks, π, g, hks, hg⟩ := h
  have hBe := seedB_eq hks
  intro ℓ w hw
  have hw' : IsChordlessCycle (seedOf Q0 ks).B (π.symm ∘ w) := by
    rw [seedOf_B, hks]; exact isChordlessCycle_relabel π hw
  have hc := cntA_chordless hskew hup ℓ ks (π.symm ∘ w) hw'
  have hcnt : cntA (seedOf Q0 ks).B (aT Q0 ks) (π.symm ∘ w) =
      cntA B (fun x y => aT Q0 ks (π.symm x) (π.symm y)) w := by
    unfold cntA edgeT
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, hBe]
  have hexp : expV (seedOf Q0 ks).B (π.symm ∘ w) = expV B w := by
    have hf : IsFwd (seedOf Q0 ks).B (π.symm ∘ w) ↔ IsFwd B w := by
      simp only [IsFwd, Function.comp_apply, hBe]
    have hb : IsBwd (seedOf Q0 ks).B (π.symm ∘ w) ↔ IsBwd B w := by
      simp only [IsBwd, Function.comp_apply, hBe]
    unfold expV; simp only [hf, hb]
  rw [hcnt, hexp] at hc
  have hsum : wind B o w - cntA B (fun x y => aT Q0 ks (π.symm x) (π.symm y)) w = 0 := by
    rw [wind_eq_sum_eta]
    unfold cntA
    rw [← Finset.sum_sub_distrib,
      Finset.sum_congr rfl (fun i _ => hg (w i) (w (finRotate ℓ i)) (hw.adj i))]
    exact sum_coboundary_cycle w g
  unfold expV at hc
  linarith

/-- Orders of `Λ` of a mutation-acyclic quiver satisfy `SeedPot` for an acyclic seed. -/
lemma seedPot_of_inLambda {B : Mat n} (hB : IsSkew B) (hMA : MutationAcyclic B)
    {o : Equiv.Perm (Fin n)} (hΛ : InLambda B o) :
    ∃ Q0 : Mat n, IsSkew Q0 ∧ UpperLabelled Q0 ∧ SeedPot Q0 B o := by
  obtain ⟨Q0, ks, π, hskew, hup, hks, -⟩ := exists_acyclic_seed hB hMA
  have hBe := seedB_eq hks
  set A : Fin n → Fin n → ℤ := fun x y => aT Q0 ks (π.symm x) (π.symm y) with hA
  have hAsym : ∀ x y, A x y = A y x := fun x y => aT_symm hskew hup ks _ _
  obtain ⟨g, hg⟩ := exists_potential hB (f := fun v w => eta B o v w - edgeT B A v w)
    (fun v w => by
      show eta B o w v - edgeT B A w v = -(eta B o v w - edgeT B A v w)
      rw [eta_anti hB o v w, edgeT_anti hB hAsym v w]; ring)
    (fun ℓ w hw => by
      have h1 := hΛ ℓ w hw
      have hw' : IsChordlessCycle (seedOf Q0 ks).B (π.symm ∘ w) := by
        rw [seedOf_B, hks]; exact isChordlessCycle_relabel π hw
      have hc := cntA_chordless hskew hup ℓ ks (π.symm ∘ w) hw'
      have hcnt : cntA (seedOf Q0 ks).B (aT Q0 ks) (π.symm ∘ w) = cntA B A w := by
        unfold cntA edgeT
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Function.comp_apply, hBe, hA]
      have hexp : expV (seedOf Q0 ks).B (π.symm ∘ w) = expV B w := by
        have hf : IsFwd (seedOf Q0 ks).B (π.symm ∘ w) ↔ IsFwd B w := by
          simp only [IsFwd, Function.comp_apply, hBe]
        have hb : IsBwd (seedOf Q0 ks).B (π.symm ∘ w) ↔ IsBwd B w := by
          simp only [IsBwd, Function.comp_apply, hBe]
        unfold expV; simp only [hf, hb]
      rw [hcnt, hexp] at hc
      unfold expV at hc
      rw [Finset.sum_sub_distrib]
      unfold cntA at hc
      rw [wind_eq_sum_eta] at h1
      linarith)
  exact ⟨Q0, hskew, hup, ks, π, g, hks, hg⟩

/-- For a mutation-acyclic quiver, every order of `Λ(B)` is totally proper. -/
theorem totallyProper_of_inLambda {B : Mat n} (hB : IsSkew B) (hMA : MutationAcyclic B)
    {o : Equiv.Perm (Fin n)} (hΛ : InLambda B o) : TotallyProper B o := by
  obtain ⟨Q0, hskew, hup, hsp⟩ := seedPot_of_inLambda hB hMA hΛ
  intro q hq
  have h1 := seedPot_of_pmClass hskew hup (p := (B, o)) hB hsp hq
  exact isProperCOQ_of_inLambda (PMClass.isSkew (p := (B, o)) hB hq)
    (inLambda_of_seedPot hskew hup h1)

/-- **[Ne, Thm 1.1]** Every mutation-acyclic quiver is totally proper: it has a cyclic ordering such
that every COQ in the proper mutation class is proper. -/
theorem neville_thm_1_1 {B : Mat n} (hB : IsSkew B) (hMA : MutationAcyclic B) :
    IsTotallyProperQuiver B := by
  obtain ⟨o, ho⟩ := lambda_nonempty hB hMA
  exact ⟨o, totallyProper_of_inLambda hB hMA ho⟩

/-- For a mutation-acyclic quiver, a cyclic ordering is totally proper iff every chordless cycle has
winding number `1`, `-1` or `0` according as it is forward oriented, backward oriented or neither
([Ne, Thm 1.1] with [FN, Cor 14.10]). -/
theorem neville_totallyProper_iff {B : Mat n} (hB : IsSkew B) (hMA : MutationAcyclic B)
    (o : Equiv.Perm (Fin n)) : TotallyProper B o ↔ InLambda B o :=
  ⟨fn_cor_14_10 hB, totallyProper_of_inLambda hB hMA⟩

/-! ### Acyclic quivers with a compatible ordering -/

/-- A linear order compatible with the arrows (every arrow goes forward) has winding number `0` on
every chordless cycle, and no cycle is oriented. -/
lemma inLambda_of_topological {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)}
    (htop : ∀ v w, 0 < B v w → opos o v < opos o w) : InLambda B o := by
  intro ℓ w hw
  have heta : ∀ v x, eta B o v x = 0 := by
    intro v x; unfold eta
    rcases lt_trichotomy (B v x) 0 with h | h | h
    · have := htop x v (by rw [hB]; linarith); split_ifs <;> omega
    · simp [h]
    · have := htop v x h; split_ifs <;> omega
  have hwind : wind B o w = 0 := by
    rw [wind_eq_sum_eta]; simp [heta]
  have h3 := hw.three
  have hnf : ¬ IsFwd B w := by
    intro hf
    have hpos : ∀ i, (opos o (w i) : ℤ) < opos o (w (finRotate ℓ i)) := fun i => by
      exact_mod_cast htop _ _ (hf i)
    have hz := sum_coboundary_cycle w (fun v => (opos o v : ℤ))
    have : ∑ i, ((opos o (w i) : ℤ) - opos o (w (finRotate ℓ i))) < 0 := by
      apply Finset.sum_neg (fun i _ => by linarith [hpos i])
      exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    linarith
  have hnb : ¬ IsBwd B w := by
    intro hb
    have hpos : ∀ i, (opos o (w (finRotate ℓ i)) : ℤ) < opos o (w i) := fun i => by
      exact_mod_cast htop _ _ (by rw [hB]; linarith [hb i])
    have hz := sum_coboundary_cycle w (fun v => (opos o v : ℤ))
    have : 0 < ∑ i, ((opos o (w i) : ℤ) - opos o (w (finRotate ℓ i))) := by
      apply Finset.sum_pos (fun i _ => by linarith [hpos i])
      exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    linarith
  rw [hwind, if_neg hnf, if_neg hnb]

lemma mutationAcyclic_of_topological {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)}
    (htop : ∀ v w, 0 < B v w → opos o v < opos o w) : MutationAcyclic B := by
  refine IsAcyclic.mutationAcyclic ⟨o, fun a b hab => ?_⟩
  simp only [relabel_apply]
  by_contra hneg
  have := htop (o b) (o a) (by rw [hB]; linarith)
  simp only [opos, Equiv.symm_apply_apply] at this
  exact absurd hab (not_lt.2 (Fin.le_def.2 this.le))

/-- **[Ne, Rem 1.2]** ([FN, Obs 11.6, Conj 15.9]): an acyclic quiver, with the cyclic ordering obtained
from any linear ordering in which every arrow goes forward, is a totally proper COQ. -/
theorem neville_rem_1_2 {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)}
    (htop : ∀ v w, 0 < B v w → opos o v < opos o w) : TotallyProper B o :=
  totallyProper_of_inLambda hB (mutationAcyclic_of_topological hB htop)
    (inLambda_of_topological hB htop)

/-! ### Out- and in-neighbourhoods ([Ne, Thm 4.4]) -/

lemma wind_vec3 (B : Mat n) (o : Equiv.Perm (Fin n)) (a b c : Fin n) :
    wind B o ![a, b, c] = eta B o a b + eta B o b c + eta B o c a := by
  rw [wind_three]; rfl

lemma isFwd_vec3 {B : Mat n} {a b c : Fin n} :
    IsFwd B ![a, b, c] ↔ 0 < B a b ∧ 0 < B b c ∧ 0 < B c a := isFwd_three

lemma isBwd_vec3 {B : Mat n} {a b c : Fin n} :
    IsBwd B ![a, b, c] ↔ B a b < 0 ∧ B b c < 0 ∧ B c a < 0 := isBwd_three

lemma triangle_chordless {B : Mat n} (hB : IsSkew B) {a b c : Fin n} (hab : B a b ≠ 0)
    (hbc : B b c ≠ 0) (hca : B c a ≠ 0) : IsChordlessCycle B ![a, b, c] where
  three := le_rfl
  inj := by
    have h1 := ne_of_joined hB hab; have h2 := ne_of_joined hB hbc; have h3 := ne_of_joined hB hca
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all
  adj i := by fin_cases i <;> simpa
  chordless i j hij h1 h2 := by fin_cases i <;> fin_cases j <;> simp_all

/-- Cone over a closed walk: if `v` is joined to every `w i` by an arrow out of `v` (or every arrow
into `v`) and `o ∈ Λ(B)`, then the closed walk has winding number `0`. -/
lemma wind_cone {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} (hΛ : InLambda B o)
    {v : Fin n} {ℓ : ℕ} {w : Fin ℓ → Fin n} (hadj : ∀ i, B (w i) (w (finRotate ℓ i)) ≠ 0)
    (hcone : (∀ i, 0 < B v (w i)) ∨ (∀ i, 0 < B (w i) v)) : wind B o w = 0 := by
  have htri : ∀ i, eta B o v (w i) + eta B o (w i) (w (finRotate ℓ i)) +
      eta B o (w (finRotate ℓ i)) v = 0 := by
    intro i
    have hv1 : B v (w i) ≠ 0 := by
      rcases hcone with h | h
      · exact (h i).ne'
      · rw [hB]; exact neg_ne_zero.2 (h i).ne'
    have hv2 : B (w (finRotate ℓ i)) v ≠ 0 := by
      rcases hcone with h | h
      · rw [hB]; exact neg_ne_zero.2 (h _).ne'
      · exact (h _).ne'
    have hc := triangle_chordless hB hv1 (hadj i) hv2
    have := hΛ 3 _ hc
    rw [wind_vec3] at this
    rw [this]
    simp only [isFwd_vec3, isBwd_vec3]
    rcases hcone with h | h
    · have h1 := h i; have h2 := h (finRotate ℓ i)
      have h3 : B (w (finRotate ℓ i)) v < 0 := by rw [hB]; linarith
      rw [if_neg (fun hh => by linarith [hh.2.2]), if_neg (fun hh => by linarith [hh.1])]
    · have h1 := h i; have h2 := h (finRotate ℓ i)
      have h3 : B v (w i) < 0 := by rw [hB]; linarith
      rw [if_neg (fun hh => by linarith [hh.1]), if_neg (fun hh => by linarith [hh.2.2])]
  have hsum := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => htri i)
  rw [Finset.sum_const_zero] at hsum
  rw [wind_eq_sum_eta]
  have e1 : ∑ i, eta B o (w (finRotate ℓ i)) v = ∑ i, eta B o (w i) v :=
    Equiv.sum_comp (finRotate ℓ) (fun i => eta B o (w i) v)
  have e2 : ∀ i, eta B o (w i) v = -eta B o v (w i) := fun i => eta_anti hB o v (w i)
  simp only [Finset.sum_add_distrib] at hsum
  rw [e1] at hsum
  simp only [e2, Finset.sum_neg_distrib] at hsum
  linarith

/-- **[Ne, Thm 4.4]** (for every quiver with `Λ(B) ≠ ∅`, in particular every mutation-acyclic
quiver): for every vertex `v`, the subquivers supported on `Out(v)` and on `In(v)` contain no
oriented cycle. -/
theorem neville_thm_4_4_of_lambda {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)}
    (hΛ : InLambda B o) (v : Fin n) {ℓ : ℕ} (hℓ : 0 < ℓ) (w : Fin ℓ → Fin n)
    (hS : (∀ i, 0 < B v (w i)) ∨ (∀ i, 0 < B (w i) v)) :
    ¬ ∀ i, 0 < B (w i) (w (finRotate ℓ i)) := by
  intro hcyc
  have h0 := wind_cone hB hΛ (fun i => (hcyc i).ne') hS
  -- an oriented closed walk winds at least once
  have hdesc : ∃ i, opos o (w (finRotate ℓ i)) < opos o (w i) := by
    by_contra hno
    push Not at hno
    have hne : ∀ i, w i ≠ w (finRotate ℓ i) := fun i e => by
      have := hcyc i; rw [e] at this; have := hB (w (finRotate ℓ i)) (w (finRotate ℓ i)); omega
    have hpos : ∀ i, (opos o (w i) : ℤ) < opos o (w (finRotate ℓ i)) := fun i => by
      have := hno i; have := opos_injective' o (hne i); exact_mod_cast (by omega)
    have hz := sum_coboundary_cycle w (fun v => (opos o v : ℤ))
    have : ∑ i, ((opos o (w i) : ℤ) - opos o (w (finRotate ℓ i))) < 0 := by
      apply Finset.sum_neg (fun i _ => by linarith [hpos i])
      exact ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
    linarith
  obtain ⟨i0, hi0⟩ := hdesc
  rw [wind_eq_sum_eta] at h0
  have hnn : ∀ i, 0 ≤ eta B o (w i) (w (finRotate ℓ i)) := fun i => by
    rw [eta_of_pos (hcyc i)]; split_ifs <;> omega
  have hpos : 0 < eta B o (w i0) (w (finRotate ℓ i0)) := by
    rw [eta_of_pos (hcyc i0), if_pos hi0]; norm_num
  have : 0 < ∑ i, eta B o (w i) (w (finRotate ℓ i)) :=
    lt_of_lt_of_le hpos (Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ i0))
  linarith

/-- **[Ne, Thm 4.4]** If `Q` is mutation-acyclic and `v` is a vertex, the subquiver supported on
`Out(v)` (resp. `In(v)`) is acyclic: it contains no oriented cycle. -/
theorem neville_thm_4_4 {B : Mat n} (hB : IsSkew B) (hMA : MutationAcyclic B) (v : Fin n) {ℓ : ℕ}
    (hℓ : 0 < ℓ) (w : Fin ℓ → Fin n) (hS : (∀ i, 0 < B v (w i)) ∨ (∀ i, 0 < B (w i) v)) :
    ¬ ∀ i, 0 < B (w i) (w (finRotate ℓ i)) := by
  obtain ⟨o, ho⟩ := lambda_nonempty hB hMA
  exact neville_thm_4_4_of_lambda hB ho v hℓ w hS

/-! Old names (numbers counted with hidden environments of the source). -/

@[deprecated neville_thm_4_4 (since := "2026-12-08")] alias neville_thm_4_5 := neville_thm_4_4
@[deprecated neville_thm_4_4_of_lambda (since := "2026-12-08")]
alias neville_thm_4_5_of_lambda := neville_thm_4_4_of_lambda

end QuiverMutation.COQ
