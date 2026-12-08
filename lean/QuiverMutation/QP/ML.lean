import QuiverMutation.QP.Calc

/-!
# Linear compactness: images of closed subspaces are closed (replaces DWZ I, §10, Lemmas 10.1–10.5)

For `X = ι → CPA Q k` (with the product filtration), a closed subspace `Z ⊆ X` and a continuous linear map
`L : X → CPA Q' k`, the image `L(Z)` is closed (`ML.image_closed`). Proof (Mittag-Leffler): the truncations to
paths of length `< N` of the sets `Yₙ = {z ∈ Z | L z ≡ g mod 𝔪ⁿ}` are cosets of a decreasing sequence of subspaces of a
finite-dimensional space, hence stabilize; a compatible sequence of representatives converges to a preimage of `g`.
-/

namespace QuiverMutation.QP

open Finset Quiv CPA SubstData Path

variable {V : Type} [Fintype V] [DecidableEq V] {k : Type} [Field k]

namespace ML

variable {Q Q' : Quiv V} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The product filtration on `X = ι → CPA Q k`. -/
def MX (n : ℕ) : Submodule k (ι → CPA Q k) := Submodule.pi Set.univ fun _ => (M n : Submodule k (CPA Q k))

lemma mem_MX {n : ℕ} {z : ι → CPA Q k} : z ∈ (MX n : Submodule k (ι → CPA Q k)) ↔ ∀ i, z i ∈ M n := by
  simp [MX, Submodule.mem_pi]

lemma MX_anti {n n' : ℕ} (h : n' ≤ n) : (MX n : Submodule k (ι → CPA Q k)) ≤ MX n' := fun z hz => by
  rw [mem_MX] at hz ⊢; exact fun i => M_anti h (hz i)

/-- The truncation to paths of length `< N`. -/
noncomputable def trunc (N : ℕ) : (ι → CPA Q k) →ₗ[k] (ι × ↥(Path.pathsLT N : Finset (Path Q)) → k) where
  toFun z ip := (z ip.1).coeff ip.2
  map_add' z z' := by ext ip; simp
  map_smul' c z := by ext ip; simp

lemma trunc_eq_iff {N : ℕ} {z z' : ι → CPA Q k} : trunc N z = trunc N z' ↔ z - z' ∈ (MX N : Submodule k _) := by
  rw [mem_MX]
  constructor
  · intro h i p hp
    have := congrFun h (i, ⟨p, by simpa using hp⟩)
    simp only [trunc, LinearMap.coe_mk, AddHom.coe_mk] at this
    simp [this]
  · intro h
    ext ⟨i, p, hp⟩
    have := h i p (by simpa using hp)
    simp only [Pi.sub_apply, coeff_sub, sub_eq_zero] at this
    simpa [trunc] using this

/-- A closed subspace of `X`. -/
def IsClosedX (Z : Submodule k (ι → CPA Q k)) : Prop :=
  ∀ z, (∀ n, ∃ z' ∈ Z, z - z' ∈ (MX n : Submodule k _)) → z ∈ Z

/-- A continuous linear map on `X`. -/
def ContX (L : (ι → CPA Q k) →ₗ[k] CPA Q' k) : Prop :=
  ∀ N, ∃ n, ∀ z, z ∈ (MX n : Submodule k (ι → CPA Q k)) → L z ∈ (M N : Submodule k (CPA Q' k))

/-- An antitone sequence of subspaces of a finite-dimensional space stabilizes. -/
lemma antitone_stabilizes {E : Type} [AddCommGroup E] [Module k E] [FiniteDimensional k E]
    (S : ℕ → Submodule k E) (hS : Antitone S) : ∃ n₀, ∀ n, n₀ ≤ n → S n = S n₀ := by
  classical
  have hex : ∃ v, ∃ n, Module.finrank k (S n) = v := ⟨_, 0, rfl⟩
  obtain ⟨n₀, hn₀⟩ := Nat.find_spec hex
  refine ⟨n₀, fun n hn => ?_⟩
  apply Submodule.eq_of_le_of_finrank_eq (hS hn)
  have h1 := Submodule.finrank_mono (hS hn)
  have h2 : Nat.find hex ≤ Module.finrank k (S n) := Nat.find_min' hex ⟨n, rfl⟩
  omega

variable (Z : Submodule k (ι → CPA Q k)) (L : (ι → CPA Q k) →ₗ[k] CPA Q' k) (g : CPA Q' k)

/-- `Yₙ = {z ∈ Z | L z - g ∈ 𝔪ⁿ}`. -/
def Y (n : ℕ) : Set (ι → CPA Q k) := {z | z ∈ Z ∧ L z - g ∈ (M n : Submodule k (CPA Q' k))}

/-- `Kₙ = {z ∈ Z | L z ∈ 𝔪ⁿ}`. -/
def K (n : ℕ) : Submodule k (ι → CPA Q k) := Z ⊓ (M n : Submodule k (CPA Q' k)).comap L

lemma K_anti : Antitone (K Z L) := fun _ _ h => inf_le_inf_left _ (Submodule.comap_mono (M_anti h))

/-- Stabilization of the truncated images of `Kₙ` at level `N`, and its consequence for the `Yₙ`. -/
lemma stab (N : ℕ) : ∃ n₀, ∀ n, n₀ ≤ n → ∀ y ∈ Y Z L g n₀, (Y Z L g n).Nonempty →
    ∃ y' ∈ Y Z L g n, trunc N y' = trunc N y := by
  obtain ⟨n₀, hn₀⟩ := antitone_stabilizes (fun n => (K Z L n).map (trunc N))
    (fun a b h => Submodule.map_mono (K_anti Z L h))
  refine ⟨n₀, fun n hn y hy hne => ?_⟩
  obtain ⟨yn, hyn⟩ := hne
  have hdiff : y - yn ∈ K Z L n₀ := by
    refine ⟨Z.sub_mem hy.1 hyn.1, ?_⟩
    show L (y - yn) ∈ (M n₀ : Submodule k (CPA Q' k))
    rw [map_sub, show L y - L yn = (L y - g) - (L yn - g) by abel]
    exact Submodule.sub_mem _ hy.2 (M_anti hn hyn.2)
  have : trunc N (y - yn) ∈ (K Z L n).map (trunc N) := by
    rw [hn₀ n hn]; exact Submodule.mem_map_of_mem hdiff
  obtain ⟨κ, hκ, hκe⟩ := Submodule.mem_map.mp this
  refine ⟨yn + κ, ⟨Z.add_mem hyn.1 hκ.1, ?_⟩, ?_⟩
  · rw [map_add, add_sub_right_comm]
    exact Submodule.add_mem _ hyn.2 hκ.2
  · rw [map_add, hκe, map_sub, add_sub_cancel]

/-- **Images of closed subspaces under continuous linear maps are closed.** -/
theorem image_closed (hZ : IsClosedX Z) (hL : ContX L)
    (hg : ∀ n, ∃ z ∈ Z, L z - g ∈ (M n : Submodule k (CPA Q' k))) : ∃ z ∈ Z, L z = g := by
  have hne : ∀ n, (Y Z L g n).Nonempty := fun n => by obtain ⟨z, hz, h⟩ := hg n; exact ⟨z, hz, h⟩
  choose st hst using stab Z L g
  -- a monotone majorant of the stabilization indices
  let n₁ : ℕ → ℕ := fun N => N + ∑ i ∈ range (N + 1), st i
  have hn₁ge : ∀ N, st N ≤ n₁ N := fun N => by
    have := Finset.single_le_sum (f := st) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ N)
    simp only [n₁]; omega
  have hn₁mono : ∀ N, n₁ N ≤ n₁ (N + 1) := fun N => by
    simp only [n₁, Finset.sum_range_succ _ (N + 1)]; omega
  have hn₁N : ∀ N, N ≤ n₁ N := fun N => by simp only [n₁]; omega
  have hY_anti : ∀ {a b}, a ≤ b → Y Z L g b ⊆ Y Z L g a := fun h _ hy => ⟨hy.1, M_anti h hy.2⟩
  -- the compatible sequence of representatives
  have hstep : ∀ N, ∀ y ∈ Y Z L g (n₁ N), ∃ y' ∈ Y Z L g (n₁ (N + 1)), trunc N y' = trunc N y :=
    fun N y hy => hst N (n₁ (N + 1)) ((hn₁ge N).trans (hn₁mono N)) y (hY_anti (hn₁ge N) hy) (hne _)
  choose nxt hnxt hnxte using hstep
  let ys : (N : ℕ) → {y // y ∈ Y Z L g (n₁ N)} := fun N =>
    Nat.rec ⟨(hne (n₁ 0)).some, (hne (n₁ 0)).some_mem⟩ (fun N y => ⟨nxt N y.1 y.2, hnxt N y.1 y.2⟩) N
  have hys : ∀ N, (ys (N + 1)).1 - (ys N).1 ∈ (MX N : Submodule k (ι → CPA Q k)) := fun N =>
    trunc_eq_iff.mp (hnxte N (ys N).1 (ys N).2)
  -- the limit
  let z : ι → CPA Q k := fun i => limSeq fun N => (ys (N + 1)).1 i
  have hzc : ∀ N, z - (ys (N + 1)).1 ∈ (MX (N + 1) : Submodule k (ι → CPA Q k)) := by
    intro N
    rw [mem_MX]
    intro i
    exact limSeq_sub_mem (f := fun N => (ys (N + 1)).1 i) (fun n => (mem_MX.mp (hys (n + 1))) i) N
  have hzZ : z ∈ Z := hZ z fun n => ⟨(ys (n + 1)).1, (ys (n + 1)).2.1, MX_anti (Nat.le_succ n) (hzc n)⟩
  refine ⟨z, hzZ, eq_of_forall_mem_M fun n => ?_⟩
  obtain ⟨N, hN⟩ := hL n
  set N' := max N n
  have h1 : L (z - (ys (N' + 1)).1) ∈ (M n : Submodule k (CPA Q' k)) :=
    hN _ (MX_anti (by omega) (hzc N'))
  have h2 : L (ys (N' + 1)).1 - g ∈ (M n : Submodule k (CPA Q' k)) :=
    M_anti ((by omega : n ≤ N' + 1).trans (hn₁N _)) (ys (N' + 1)).2.2
  have e : L z - g = L (z - (ys (N' + 1)).1) + (L (ys (N' + 1)).1 - g) := by rw [map_sub]; abel
  rw [e]
  exact Submodule.add_mem _ h1 h2

end ML

end QuiverMutation.QP
