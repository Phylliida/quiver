import QuiverMutation.SkewP.IgusaS

/-!
# Seed orders for skew-symmetrizable `B⁰` (SKEWP, M3)

Symmetrizable version of `SeedOrder.lean` (writeup Proposition `seedorder`). Let `IsSymz d B⁰`, `B⁰` upper
labelled, `U₀ = companionS d B⁰` (so `χ₀ = bil U₀`, `U₀ + U₀ᵀ = D A₀`, `U₀ᵀ - U₀ = D B⁰`). For a seed `t`:

* `om_seed_apply`: `d_a b^t_ab = χ₀(c_b, c_a) - χ₀(c_a, c_b)` (Nakanishi–Zelevinsky, `exchange_eq_cT_mul_mul_cS`);
* `cvec_mutate_memS_st`: along a mutation at `k`, `c_j` (`j ≠ k`) is unchanged or replaced by `s_{c_k}(c_j)`;
* `cvec_rootLen_st`: `d(c_a) = (c_a, c_a)/2 = d_a` for every `c`-vector (induction along mutations);
* **`seedOrderS_st`**: in the Speyer–Thomas order `σ` of the `c`-vectors, (a) `χ₀(c_{σ a}, c_{σ b}) =
  companionAtS d B^t σ a b` (diagonal `d_{σ a}`), (b) `StOk` for the signs, (c) the reflections `s_{c_a}` generate
  `W` (`IsWgenS`), (d) positive vectors first, (e) all are real roots.

Staged on `STAllS` (suffix `_st`).
-/

namespace QuiverMutation.SkewP

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n} {B0 : Mat n}

lemma mat_ext_mulVec {M N : Mat n} (hx : ∀ x, M *ᵥ x = N *ᵥ x) : M = N := by
  ext i j
  have hcol : ∀ M : Mat n, (M *ᵥ simple j) i = M i j := fun M => by
    simp [mulVec, dotProduct, simple, Pi.single_apply]
  rw [← hcol M, ← hcol N, hx]

lemma bil_symz_eq_companionS (h : IsSymz d B0) (hup : UpperLabelled B0) (x y : Vec n) :
    bil (symz d B0) x y = bil (companionS d B0) x y + bil (companionS d B0) y x := by
  rw [symz_eq_companionS_add h hup, bil, add_mulVec, dotProduct_add]
  congr 1
  show x ⬝ᵥ ((companionS d B0)ᵀ *ᵥ y) = y ⬝ᵥ (companionS d B0 *ᵥ x)
  rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]

/-- `d_a b^t_ab = χ₀(c_b, c_a) - χ₀(c_a, c_b)`. -/
lemma om_seed_apply (h : IsSymz d B0) (ks : List (Fin n)) (a b : Fin n) :
    d a * (seedOf B0 ks).B a b =
      bil (companionS d B0) ((seedOf B0 ks).cvec b) ((seedOf B0 ks).cvec a) -
        bil (companionS d B0) ((seedOf B0 ks).cvec a) ((seedOf B0 ks).cvec b) := by
  have := congrFun (congrFun (om_seed_eq_companionS h ks) a) b
  rw [Om_apply, transpose_mul_mul_apply] at this
  rw [this]
  change (seedOf B0 ks).cvec a ⬝ᵥ (((companionS d B0)ᵀ - companionS d B0) *ᵥ (seedOf B0 ks).cvec b) = _
  rw [sub_mulVec, dotProduct_sub]
  simp only [bil]
  congr 1
  rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]

lemma cvec_nil (B0 : Mat n) : (seedOf B0 []).cvec = simple := by
  funext a; ext j; simp [Seed.cvec, simple, Pi.single_apply, one_apply, eq_comm]

lemma rootLen_neg (d : Fin n → ℤ) (B : Mat n) (v : Vec n) : rootLen d B (-v) = rootLen d B v := by
  simp [rootLen, bil, mulVec_neg, dotProduct_neg, neg_dotProduct]

/-- `s_v (s_v x) = x`. -/
lemma reflMatS_invol (h : IsSymz d B) {v : Vec n} (hv : IsRealRoot (cartan B) v) (x : Vec n) :
    reflMatS d B v *ᵥ (reflMatS d B v *ᵥ x) = x := by
  have hdv := realRoot_rootLen_dvd h hv x
  have hpos := realRoot_rootLen_pos h hv
  obtain ⟨c, hc⟩ := hdv
  rw [reflMatS_mulVec h hv, reflMatS_mulVec h hv]
  have e1 : bil (symz d B) v x / rootLen d B v = c := by rw [hc, Int.mul_ediv_cancel_left _ hpos.ne']
  have e2 : bil (symz d B) v (x - c • v) = -(rootLen d B v * c) := by
    simp only [bil, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have := realRoot_bil_self h hv
    simp only [bil] at this hc
    rw [this, hc]; ring
  rw [e1, e2, show -(rootLen d B v * c) = rootLen d B v * (-c) by ring,
    Int.mul_ediv_cancel_left _ hpos.ne']
  ext i; simp

lemma reflMatS_mul_self (h : IsSymz d B) {v : Vec n} (hv : IsRealRoot (cartan B) v) :
    reflMatS d B v * reflMatS d B v = 1 :=
  mat_ext_mulVec fun x => by rw [← mulVec_mulVec, reflMatS_invol h hv, one_mulVec]

/-- `s_{-v} = s_v`. -/
lemma reflMatS_neg (h : IsSymz d B) {v : Vec n} (hv : IsRealRoot (cartan B) v) :
    reflMatS d B (-v) = reflMatS d B v := by
  refine mat_ext_mulVec fun x => ?_
  rw [reflMatS_mulVec h (realRoot_neg h hv), reflMatS_mulVec h hv, rootLen_neg]
  have : bil (symz d B) (-v) x = -bil (symz d B) v x := by simp [bil, neg_dotProduct]
  rw [this, Int.neg_ediv_of_dvd (realRoot_rootLen_dvd h hv x)]
  ext i; simp

/-- `s_{s_v u} = s_v s_u s_v`. -/
lemma reflMatS_conj (h : IsSymz d B) {v u : Vec n} (hv : IsRealRoot (cartan B) v)
    (hu : IsRealRoot (cartan B) u) :
    reflMatS d B (reflMatS d B v *ᵥ u) = reflMatS d B v * reflMatS d B u * reflMatS d B v := by
  refine mat_ext_mulVec fun x => ?_
  have hsu := realRoot_reflMatS h hv hu
  have e1 : rootLen d B (reflMatS d B v *ᵥ u) = rootLen d B u := by
    simp only [rootLen]; rw [bil_symz_reflMatS h hv]
  have e2 : bil (symz d B) (reflMatS d B v *ᵥ u) x = bil (symz d B) u (reflMatS d B v *ᵥ x) := by
    conv_lhs => rw [← reflMatS_invol h hv x]
    rw [bil_symz_reflMatS h hv]
  rw [reflMatS_mulVec h hsu, e1, e2, ← mulVec_mulVec, ← mulVec_mulVec, reflMatS_mulVec h hu (reflMatS d B v *ᵥ x),
    mulVec_sub, mulVec_smul, reflMatS_invol h hv]

/-! ### Generation -/

/-- The matrices in the group generated by the reflections `s_{g_i}` (symmetrizable reflections). -/
inductive IsWgenS (d : Fin n → ℤ) (B : Mat n) (gs : Fin n → Vec n) : Mat n → Prop
  | one : IsWgenS d B gs 1
  | mul (i : Fin n) {M : Mat n} : IsWgenS d B gs M → IsWgenS d B gs (reflMatS d B (gs i) * M)

lemma IsWgenS.comp {gs : Fin n → Vec n} {M N : Mat n} (hM : IsWgenS d B gs M) (hN : IsWgenS d B gs N) :
    IsWgenS d B gs (M * N) := by
  induction hM with
  | one => simpa using hN
  | mul i _ ih => rw [Matrix.mul_assoc]; exact .mul i ih

lemma IsWgenS.gen {gs : Fin n → Vec n} (i : Fin n) : IsWgenS d B gs (reflMatS d B (gs i)) := by
  simpa using IsWgenS.mul i (IsWgenS.one (d := d) (B := B) (gs := gs))

lemma IsWgenS.mono {gs gs' : Fin n → Vec n} {M : Mat n} (h : IsWgenS d B gs M)
    (hsub : ∀ a, IsWgenS d B gs' (reflMatS d B (gs a))) : IsWgenS d B gs' M := by
  induction h with
  | one => exact .one
  | mul a _ ih => exact (hsub a).comp ih

lemma IsWgenS.exists_list {gs : Fin n → Vec n} {M : Mat n} (h : IsWgenS d B gs M)
    (τ : Equiv.Perm (Fin n)) : ∃ L : List (Fin n), M = (L.map fun a => reflMatS d B (gs (τ a))).prod := by
  induction h with
  | one => exact ⟨[], by simp⟩
  | @mul a M _ ih =>
    obtain ⟨L, hL⟩ := ih
    refine ⟨τ.symm a :: L, ?_⟩
    rw [List.map_cons, List.prod_cons, ← hL, Equiv.apply_symm_apply]

/-! ### One mutation -/

/-- Along a mutation at `k`, `c_j` (`j ≠ k`) is unchanged or replaced by `s_{c_k}(c_j)`. -/
lemma cvec_mutate_memS_st (hST : STAllS) (h : IsSymz d B0) (hup : UpperLabelled B0)
    (ks : List (Fin n)) (hlen : ∀ a, rootLen d B0 ((seedOf B0 ks).cvec a) = d a) {k j : Fin n}
    (hjk : j ≠ k) :
    ((seedOf B0 ks).mutate k).cvec j = (seedOf B0 ks).cvec j ∨
      ((seedOf B0 ks).mutate k).cvec j =
        reflMatS d B0 ((seedOf B0 ks).cvec k) *ᵥ (seedOf B0 ks).cvec j := by
  set t := seedOf B0 ks with ht
  obtain ⟨hroots, hob, -⟩ := (hST n d B0 h hup t.cvec).1 ⟨ks, 1, fun _ => rfl⟩
  obtain ⟨τ, hIS, hpos⟩ := seedGramS_st hST h hup ks
  have hbc := bil_symz_eq_companionS h hup
  have hb := om_seed_apply h ks k j
  rw [← ht] at hb
  set p := τ.symm k
  set q := τ.symm j
  have hτp : τ p = k := Equiv.apply_symm_apply τ k
  have hτq : τ q = j := Equiv.apply_symm_apply τ j
  have hpq : p ≠ q := fun h => hjk (by rw [← hτq, ← hτp, h])
  have hISkj : q < p → bil (companionS d B0) (t.cvec k) (t.cvec j) = 0 := fun h => by
    have := hIS q p h; simp only [hτp, hτq] at this; exact this
  have hISjk : p < q → bil (companionS d B0) (t.cvec j) (t.cvec k) = 0 := fun h => by
    have := hIS p q h; simp only [hτp, hτq] at this; exact this
  have hxor := fun a => realRootS_sign h (hroots a)
  have hdk := h.pos k
  have hrefl : reflMatS d B0 (t.cvec k) *ᵥ t.cvec j =
      t.cvec j - (bil (symz d B0) (t.cvec k) (t.cvec j) / d k) • t.cvec k := by
    rw [reflMatS_mulVec h (hroots k), hlen k]
  rcases hxor k with hk | hk
  · have hc := (cvec_mutate_ne hjk).1 hk
    rcases lt_or_gt_of_ne hpq with hlt | hlt
    · -- `c_k` before `c_j`
      have h0 := hISjk hlt
      by_cases hbpos : 0 < t.B k j
      · right
        have hq : bil (symz d B0) (t.cvec k) (t.cvec j) / d k = -t.B k j := by
          rw [hbc, h0, add_zero, show bil (companionS d B0) (t.cvec k) (t.cvec j) = d k * (-t.B k j) by
            rw [h0] at hb; linarith, Int.mul_ediv_cancel_left _ hdk.ne']
        rw [hc, hrefl, hq, show pos (t.B k j) = t.B k j from max_eq_left hbpos.le, neg_smul, sub_neg_eq_add]
      · left
        rw [hc, show pos (t.B k j) = 0 from max_eq_right (not_lt.1 hbpos), zero_smul, add_zero]
    · -- `c_j` before `c_k`: both positive, and `d_k b_kj = χ₀(c_j, c_k) = (c_j, c_k) ≤ 0`
      left
      have h0 := hISkj hlt
      have hj : Nonneg (t.cvec j) := by
        have := hpos q p hlt
        rw [hτp, hτq] at this
        rcases hxor j with h | h
        · exact h
        · exact absurd ⟨h, hk⟩ this
      have hle : bil (symz d B0) (t.cvec j) (t.cvec k) ≤ 0 := hob j k hjk (Or.inl ⟨hj, hk⟩)
      have hbk : t.B k j ≤ 0 := by
        rw [hbc, h0, add_zero] at hle; rw [h0, sub_zero] at hb
        by_contra hc'; have hc'' := not_le.1 hc'; nlinarith
      rw [hc, show pos (t.B k j) = 0 from max_eq_right hbk, zero_smul, add_zero]
  · have hc := (cvec_mutate_ne hjk).2 hk
    rcases lt_or_gt_of_ne hpq with hlt | hlt
    · -- `c_k` before `c_j`: both negative, and `d_k b_kj = -(c_k, c_j) ≥ 0`
      left
      have h0 := hISjk hlt
      have hj : Nonpos (t.cvec j) := by
        have := hpos p q hlt
        rw [hτp, hτq] at this
        rcases hxor j with h | h
        · exact absurd ⟨hk, h⟩ this
        · exact h
      have hle : bil (symz d B0) (t.cvec k) (t.cvec j) ≤ 0 := hob k j (Ne.symm hjk) (Or.inr ⟨hk, hj⟩)
      have hbk : 0 ≤ t.B k j := by
        rw [hbc, h0, add_zero] at hle; rw [h0, zero_sub] at hb
        by_contra hc'; have hc'' := not_le.1 hc'; nlinarith
      rw [hc, show pos (-t.B k j) = 0 from max_eq_right (by linarith), zero_smul, add_zero]
    · -- `c_j` before `c_k`
      have h0 := hISkj hlt
      by_cases hbneg : t.B k j < 0
      · right
        have hq : bil (symz d B0) (t.cvec k) (t.cvec j) / d k = t.B k j := by
          rw [hbc, h0, zero_add, show bil (companionS d B0) (t.cvec j) (t.cvec k) = d k * t.B k j by
            rw [h0] at hb; linarith, Int.mul_ediv_cancel_left _ hdk.ne']
        rw [hc, hrefl, hq, show pos (-t.B k j) = -t.B k j from max_eq_left (by linarith), neg_smul,
          sub_eq_add_neg]
      · left
        rw [hc, show pos (-t.B k j) = 0 from max_eq_right (by linarith), zero_smul, add_zero]

/-- **`d(c_a) = d_a`** for every `c`-vector of every seed. -/
theorem cvec_rootLen_st (hST : STAllS) (h : IsSymz d B0) (hup : UpperLabelled B0) (ks : List (Fin n)) :
    ∀ a, rootLen d B0 ((seedOf B0 ks).cvec a) = d a := by
  induction ks using List.reverseRecOn with
  | nil => intro a; rw [cvec_nil]; exact rootLen_simple d B0 a
  | append_singleton ks k ih =>
    intro a
    rw [seedOf_append_singleton]
    have hroots : ∀ a, IsRealRoot (cartan B0) ((seedOf B0 ks).cvec a) :=
      ((hST n d B0 h hup (seedOf B0 ks).cvec).1 ⟨ks, 1, fun _ => rfl⟩).1
    by_cases hak : a = k
    · subst hak; rw [cvec_mutate_self, rootLen_neg]; exact ih a
    · rcases cvec_mutate_memS_st hST h hup ks ih hak with e | e
      · rw [e]; exact ih a
      · rw [e, ← ih a]; simp only [rootLen]; rw [bil_symz_reflMatS h (hroots k)]

/-- **The reflections in the `c`-vectors of any seed generate `W`.** -/
theorem cvec_generateS_st (hST : STAllS) (h : IsSymz d B0) (hup : UpperLabelled B0) (ks : List (Fin n))
    (i : Fin n) : IsWgenS d B0 (seedOf B0 ks).cvec (rS B0 i) := by
  induction ks using List.reverseRecOn generalizing i with
  | nil =>
    rw [cvec_nil, ← reflMatS_simple h]; exact IsWgenS.gen i
  | append_singleton ks k ih =>
    rw [seedOf_append_singleton]
    set t := seedOf B0 ks
    have hroots : ∀ a, IsRealRoot (cartan B0) (t.cvec a) :=
      ((hST n d B0 h hup t.cvec).1 ⟨ks, 1, fun _ => rfl⟩).1
    have hlen := cvec_rootLen_st hST h hup ks
    have hsub : ∀ a, IsWgenS d B0 (t.mutate k).cvec (reflMatS d B0 (t.cvec a)) := by
      intro a
      have hk' : reflMatS d B0 ((t.mutate k).cvec k) = reflMatS d B0 (t.cvec k) := by
        rw [cvec_mutate_self, reflMatS_neg h (hroots k)]
      by_cases hak : a = k
      · subst hak; rw [← hk']; exact IsWgenS.gen a
      · rcases cvec_mutate_memS_st hST h hup ks hlen hak with e | e
        · rw [← e]; exact IsWgenS.gen a
        · have hu : IsRealRoot (cartan B0) ((t.mutate k).cvec a) := by
            rw [e]; exact realRoot_reflMatS h (hroots k) (hroots a)
          have hca : t.cvec a = reflMatS d B0 (t.cvec k) *ᵥ (t.mutate k).cvec a := by
            rw [e, reflMatS_invol h (hroots k)]
          rw [hca, reflMatS_conj h (hroots k) hu, ← hk']
          exact ((IsWgenS.gen k).comp (IsWgenS.gen a)).comp (IsWgenS.gen k)
    exact (ih i).mono hsub

/-! ### Seed orders -/

/-- **Proposition `seedorder`, skew-symmetrizable** (staged on `STAllS`). -/
theorem seedOrderS_st (hST : STAllS) (h : IsSymz d B0) (hup : UpperLabelled B0) (ks : List (Fin n)) :
    ∃ σ : Equiv.Perm (Fin n),
      (∀ a b, bil (companionS d B0) ((seedOf B0 ks).cvec (σ a)) ((seedOf B0 ks).cvec (σ b)) =
        companionAtS d (seedOf B0 ks).B σ a b) ∧
      StOk (companionAtS d (seedOf B0 ks).B σ)
        (fun a => if Nonneg ((seedOf B0 ks).cvec (σ a)) then 1 else -1) ∧
      (∀ i, ∃ L : List (Fin n), rS B0 i =
        (L.map fun a => reflMatS d B0 ((seedOf B0 ks).cvec (σ a))).prod) ∧
      (∀ a b, a < b → ¬ (Nonpos ((seedOf B0 ks).cvec (σ a)) ∧
        Nonneg ((seedOf B0 ks).cvec (σ b)))) ∧
      (∀ a, IsRealRoot (cartan B0) ((seedOf B0 ks).cvec (σ a))) := by
  set t := seedOf B0 ks with ht
  obtain ⟨hroots, hob, -⟩ := (hST n d B0 h hup t.cvec).1 ⟨ks, 1, fun _ => rfl⟩
  obtain ⟨τ, hIS, hpos⟩ := seedGramS_st hST h hup ks
  have hlen := cvec_rootLen_st hST h hup ks
  rw [← ht] at hlen
  have hbc := bil_symz_eq_companionS h hup
  have hdiag : ∀ a, bil (companionS d B0) (t.cvec (τ a)) (t.cvec (τ a)) = d (τ a) := by
    intro a
    have h1 := realRoot_bil_self h (hroots (τ a))
    rw [hlen, hbc] at h1; omega
  have hB : ∀ a b, d (τ a) * t.B (τ a) (τ b) = bil (companionS d B0) (t.cvec (τ b)) (t.cvec (τ a)) -
      bil (companionS d B0) (t.cvec (τ a)) (t.cvec (τ b)) := fun a b => by
    have := om_seed_apply h ks (τ a) (τ b); rwa [← ht] at this
  have hsgn : ∀ c, (Nonneg (t.cvec (τ c)) ∨ Nonpos (t.cvec (τ c))) :=
    fun c => realRootS_sign h (hroots (τ c))
  have hgram : ∀ a b, bil (companionS d B0) (t.cvec (τ a)) (t.cvec (τ b)) = companionAtS d t.B τ a b := by
    intro a b
    simp only [companionAtS, companionS, relabel_apply, Function.comp_apply]
    rcases lt_trichotomy a b with hab | rfl | hab
    · rw [if_neg (ne_of_lt hab), if_pos hab]
      have := hB a b; rw [hIS a b hab] at this
      linarith
    · simp only [if_true]; exact hdiag a
    · rw [if_neg (ne_of_gt hab), if_neg (not_lt_of_gt hab)]
      exact hIS b a hab
  refine ⟨τ, hgram, fun a b hab => ⟨fun heq => ?_, fun ha hb => ?_⟩, fun i => ?_, hpos,
    fun a => hroots (τ a)⟩
  · -- same signs
    rw [← hgram]
    have hs : bil (symz d B0) (t.cvec (τ a)) (t.cvec (τ b)) =
        bil (companionS d B0) (t.cvec (τ a)) (t.cvec (τ b)) := by rw [hbc, hIS a b hab, add_zero]
    rw [← hs]
    refine hob (τ a) (τ b) (τ.injective.ne (ne_of_lt hab)) ?_
    by_cases ha : Nonneg (t.cvec (τ a))
    · have hb : Nonneg (t.cvec (τ b)) := by
        by_contra hb; simp only [if_pos ha, if_neg hb] at heq; norm_num at heq
      exact Or.inl ⟨ha, hb⟩
    · have hb : ¬ Nonneg (t.cvec (τ b)) := by
        intro hb; simp only [if_neg ha, if_pos hb] at heq; norm_num at heq
      exact Or.inr ⟨(hsgn a).resolve_left ha, (hsgn b).resolve_left hb⟩
  · -- negative before positive: impossible in the Speyer–Thomas order
    exfalso
    have hna : ¬ Nonneg (t.cvec (τ a)) := by
      intro h; simp only [if_pos h] at ha; norm_num at ha
    have hpb : Nonneg (t.cvec (τ b)) := by
      by_contra h; simp only [if_neg h] at hb; norm_num at hb
    exact hpos a b hab ⟨(hsgn a).resolve_left hna, hpb⟩
  · exact (cvec_generateS_st hST h hup ks i).exists_list τ

end QuiverMutation.SkewP
