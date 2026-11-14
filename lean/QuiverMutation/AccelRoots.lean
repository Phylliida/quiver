import QuiverMutation.Rays

/-!
# Positive pairs (writeup §8.7, facts (F2) and the distinctness of heights)

For roots `x ≠ y` of `P = P_φ` with `α = (x, y) ≥ 2`, the chain `f 0 = y`, `f 1 = x`,
`f (k+2) = α f (k+1) - f k` consists of roots, and the reflection `s_x` maps `f (j+1)` to `-g j`,
where `g` is the chain through `x, y` in the other direction (`refl_chain`). Since `s_x` inverts
only finitely many roots of `P` (`posSys_inv_finite`), the two chains cannot both stay in `P`
(`chain_not_allpos`). This replaces Dyer's canonical simple system of `⟨s_x, s_y⟩`:

* `heights_ne`: heights in a positive pair are distinct;
* `f2_bound`: if `α ≥ 3`, `h(x) < h(y)` and `αx - y ∈ P` (the move `y ↦ y - αx` changes sign),
  then `h(αx - y) ≤ h(y)/4`. The proof writes the chain from its last root `β₁` in `P` and the
  next one `-β₂`: `f (N - m) = u_{m+1} β₁ + u_m β₂` with `u_{m+1} ≥ 2 u_m`.
-/

namespace QuiverMutation

open Matrix Kac

variable {n : ℕ}

namespace Accel

/-- The chain `f 0 = y`, `f 1 = x`, `f (k+2) = α f (k+1) - f k`. -/
def chain (α : ℤ) (y x : Vec n) : ℕ → Vec n
  | 0 => y
  | 1 => x
  | (k + 2) => α • chain α y x (k + 1) - chain α y x k

/-- The integer sequence `u 0 = 0`, `u 1 = 1`, `u (m+2) = α u (m+1) - u m`. -/
def useq (α : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | (m + 2) => α * useq α (m + 1) - useq α m

lemma useq_mono {α : ℤ} (hα : 3 ≤ α) : ∀ m, 0 ≤ useq α m ∧ 2 * useq α m ≤ useq α (m + 1) := by
  intro m
  induction m with
  | zero => simp [useq]
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by linarith, ?_⟩
    show 2 * useq α (m + 1) ≤ α * useq α (m + 1) - useq α m
    nlinarith

section Chain

variable {B : Mat n} (hB : IsSkew B)
include hB

lemma chain_props {x y : Vec n} (hx : IsRealRoot (cartan B) x) (hy : IsRealRoot (cartan B) y) :
    ∀ k, IsRealRoot (cartan B) (chain (bil (cartan B) y x) y x k) ∧
      IsRealRoot (cartan B) (chain (bil (cartan B) y x) y x (k + 1)) ∧
      bil (cartan B) (chain (bil (cartan B) y x) y x k)
        (chain (bil (cartan B) y x) y x (k + 1)) = bil (cartan B) y x := by
  have hS := isCartanLike_cartan hB
  set S := cartan B
  set α := bil S y x
  set e := chain α y x
  intro k
  induction k with
  | zero => exact ⟨hy, hx, rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have he : e (k + 2) = -(reflMat S (e (k + 1)) *ᵥ e k) := by
      show α • e (k + 1) - e k = _
      rw [reflMat_mulVec, bil_comm hS, h3]; abel
    refine ⟨h2, ?_, ?_⟩
    · rw [he]; exact ((h2.reflMat_isW hS).isRealRoot h1).neg hS
    · show bil S (e (k + 1)) (α • e (k + 1) - e k) = α
      have h4 := h2.bil_self hS
      have h5 : bil S (e (k + 1)) (e k) = α := by rw [bil_comm hS]; exact h3
      simp only [bil, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul,
        smul_eq_mul] at h4 h5 ⊢
      rw [h4, h5]; ring

/-- `s_x (f (j+1)) = -g j`, where `g` is the chain through `x, y`. -/
lemma refl_chain {x y : Vec n} (hx : IsRealRoot (cartan B) x) :
    ∀ j, reflMat (cartan B) x *ᵥ chain (bil (cartan B) y x) y x (j + 1) =
      -chain (bil (cartan B) y x) x y j := by
  have hS := isCartanLike_cartan hB
  set S := cartan B
  set α := bil S y x
  have hxx := hx.bil_self hS
  have hxy : bil S x y = α := bil_comm hS x y
  have key : ∀ j, reflMat S x *ᵥ chain α y x (j + 1) = -chain α x y j ∧
      reflMat S x *ᵥ chain α y x (j + 2) = -chain α x y (j + 1) := by
    intro j
    induction j with
    | zero =>
      constructor
      · show reflMat S x *ᵥ x = -x
        rw [reflMat_mulVec, hxx]; ext i; simp; ring
      · show reflMat S x *ᵥ (α • x - y) = -y
        rw [mulVec_sub, mulVec_smul, reflMat_mulVec, reflMat_mulVec, hxx, hxy]
        ext i; simp; ring
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      show reflMat S x *ᵥ (α • chain α y x (j + 2) - chain α y x (j + 1)) =
        -(α • chain α x y (j + 1) - chain α x y j)
      rw [mulVec_sub, mulVec_smul, ih.1, ih.2]
      ext i; simp; ring
  exact fun j => (key j).1

omit hB in
lemma chain_ev (φ : Fin n → ℝ) (α : ℤ) (y x : Vec n) (k : ℕ) :
    ev φ (chain α y x (k + 2)) = α * ev φ (chain α y x (k + 1)) - ev φ (chain α y x k) :=
  Depth.ev_sub_smul φ α _ _

/-- A chain starting upwards stays in `P`. -/
lemma pos_of_le {φ : Fin n → ℝ} {x y : Vec n} (hx : x ∈ PosSys B φ) (hy : y ∈ PosSys B φ)
    (hα : 2 ≤ bil (cartan B) y x) (hxy : ev φ x ≤ ev φ y) :
    ∀ k, chain (bil (cartan B) y x) x y k ∈ PosSys B φ := by
  have hS := isCartanLike_cartan hB
  have hα' : bil (cartan B) x y = bil (cartan B) y x := bil_comm hS x y
  set α := bil (cartan B) y x
  have hroots := chain_props hB hy.1 hx.1
  rw [hα'] at hroots
  set G : ℕ → ℝ := fun k => ev φ (chain α x y k)
  have hαR : (2 : ℝ) ≤ α := by exact_mod_cast hα
  have hG : ∀ k, 0 < G k ∧ G k ≤ G (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨hx.2, hxy⟩
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      have hrec : G (k + 2) = α * G (k + 1) - G k := chain_ev φ α x y k
      refine ⟨by linarith, ?_⟩
      show G (k + 1) ≤ G (k + 2)
      rw [hrec]; nlinarith
  exact fun k => ⟨(hroots k).1, (hG k).1⟩

/-- The pairings along a chain grow, so for `α ≥ 3` the chain is injective. -/
lemma chain_inj {x y : Vec n} (hx : IsRealRoot (cartan B) x) (hy : IsRealRoot (cartan B) y)
    (hne : x ≠ y) (hα : 2 ≤ bil (cartan B) y x) :
    Function.Injective (chain (bil (cartan B) y x) y x) := by
  have hS := isCartanLike_cartan hB
  set S := cartan B
  set α := bil S y x
  set f := chain α y x
  have hpr := chain_props hB hx hy
  rcases eq_or_lt_of_le hα with h2 | h3
  · -- `α = 2`: the chain is an arithmetic progression
    have hd : ∀ k, f (k + 1) - f k = x - y := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        show (α • f (k + 1) - f k) - f (k + 1) = x - y
        rw [← h2, ← ih]; ext i; simp; ring
    have hf : ∀ k, f k = y + (k : ℤ) • (x - y) := by
      intro k
      induction k with
      | zero => simp [f, chain]
      | succ k ih =>
        have := hd k
        rw [sub_eq_iff_eq_add] at this
        rw [this, ih]; push_cast; ext i; simp; ring
    intro a b hab
    rw [hf a, hf b] at hab
    have h0 : ((a : ℤ) - b) • (x - y) = 0 := by
      have := congrArg (fun v => v - y) hab
      simp only [add_sub_cancel_left] at this
      rw [sub_smul, this, sub_self]
    have hxy : x - y ≠ 0 := sub_ne_zero.2 hne
    rcases smul_eq_zero.1 h0 with h | h
    · exact_mod_cast sub_eq_zero.1 h
    · exact absurd h hxy
  · -- `α ≥ 3`: the pairings `(f k, f (k + m)) = c m` grow
    have hα3 : 3 ≤ α := h3
    set c : ℕ → ℤ := fun m => 2 * useq α (m + 1) - α * useq α m with hc
    have hc0 : c 0 = 2 := by simp [hc, useq]
    have hc1 : c 1 = α := by simp [hc, useq]; ring
    have hcrec : ∀ m, c (m + 2) = α * c (m + 1) - c m := fun m => by
      simp only [hc, useq]; ring
    have hpair : ∀ m k, bil S (f k) (f (k + m)) = c m ∧ bil S (f k) (f (k + m + 1)) = c (m + 1) := by
      intro m
      induction m with
      | zero =>
        intro k
        refine ⟨by rw [hc0]; exact (hpr k).1.bil_self hS, by rw [hc1]; exact (hpr k).2.2⟩
      | succ m ih =>
        intro k
        refine ⟨(ih k).2, ?_⟩
        have e : f (k + (m + 1) + 1) = α • f (k + m + 1) - f (k + m) := by
          show chain α y x (k + m + 2) = _; rfl
        rw [e, hcrec]
        have h1 := (ih k).1; have h2 := (ih k).2
        simp only [bil, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul,
          smul_eq_mul] at h1 h2 ⊢
        rw [h1, h2]
    have hcinc : ∀ m, 2 ≤ c m ∧ c m < c (m + 1) := by
      intro m
      induction m with
      | zero => rw [hc0, hc1]; omega
      | succ m ih =>
        obtain ⟨h1, h2⟩ := ih
        refine ⟨by omega, ?_⟩
        rw [hcrec]; nlinarith
    intro a b hab
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      have h1 := (hpair (m + 1) a).1
      rw [show a + (m + 1) = a + m + 1 by ring, ← hab, (hpr a).1.bil_self hS] at h1
      have := hcinc (m + 1); have := hcinc m; omega
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      have h1 := (hpair (m + 1) b).1
      rw [show b + (m + 1) = b + m + 1 by ring, hab, (hpr b).1.bil_self hS] at h1
      have := hcinc (m + 1); have := hcinc m; omega

variable {φ : Fin n → ℝ} {w0 : Mat n} (hw0 : IsW (cartan B) w0) (hP : PosSys B φ = WPos B w0)
include hw0 hP

/-- **The two chains through a positive pair cannot both stay in `P`.** -/
theorem chain_not_allpos {x y : Vec n} (hx : x ∈ PosSys B φ) (hy : y ∈ PosSys B φ) (hne : x ≠ y)
    (hα : 2 ≤ bil (cartan B) y x) (hf : ∀ k, chain (bil (cartan B) y x) y x k ∈ PosSys B φ)
    (hg : ∀ k, chain (bil (cartan B) y x) x y k ∈ PosSys B φ) : False := by
  have hS := isCartanLike_cartan hB
  have hinj := chain_inj hB hx.1 hy.1 hne hα
  have hinj' : Function.Injective fun j => chain (bil (cartan B) y x) y x (j + 1) :=
    fun a b h => by simpa using hinj h
  refine Set.infinite_range_of_injective hinj' ((posSys_inv_finite hB hw0 hP
    (hx.1.reflMat_isW hS)).subset ?_)
  rintro _ ⟨j, rfl⟩
  refine ⟨hf (j + 1), fun hmem => ?_⟩
  rw [refl_chain hB hx.1 j] at hmem
  have h1 := hmem.2; have h2 := (hg j).2
  rw [ev_neg] at h1; linarith

/-- **Heights in a positive pair are distinct.** -/
theorem heights_ne (hgen : Generic B φ) {x y : Vec n} (hx : x ∈ PosSys B φ)
    (hy : y ∈ PosSys B φ) (hne : x ≠ y) (hα : 0 < bil (cartan B) y x) : ev φ x ≠ ev φ y := by
  have hS := isCartanLike_cartan hB
  intro heq
  rcases eq_or_lt_of_le (show 1 ≤ bil (cartan B) y x by omega) with h1 | h2
  · -- `α = 1`: `s_x y = y - x` is a root of height `0`
    have hr : IsRealRoot (cartan B) (reflMat (cartan B) x *ᵥ y) := (hx.1.reflMat_isW hS).isRealRoot hy.1
    rw [reflMat_mulVec, bil_comm hS, ← h1, one_smul] at hr
    apply hgen _ hr
    rw [show y - x = (1 : ℤ) • y - x by simp, Depth.ev_sub_smul]; push_cast; linarith
  · have hα2 : 2 ≤ bil (cartan B) y x := h2
    have hg := pos_of_le hB hx hy hα2 heq.le
    have hf := pos_of_le hB hy hx (by rw [bil_comm hS]; exact hα2) heq.ge
    rw [bil_comm hS] at hf
    exact chain_not_allpos hB hw0 hP hx hy hne hα2 hf hg

/-- **(F2)**: if `α ≥ 3`, `h(x) < h(y)` and `αx - y ∈ P`, then `h(αx - y) ≤ h(y)/4`. -/
theorem f2_bound (hgen : Generic B φ) {x y : Vec n} (hx : x ∈ PosSys B φ) (hy : y ∈ PosSys B φ)
    (hne : x ≠ y) (hα : 3 ≤ bil (cartan B) y x) (hxy : ev φ x < ev φ y)
    (hz : bil (cartan B) y x • x - y ∈ PosSys B φ) :
    4 * ev φ (bil (cartan B) y x • x - y) ≤ ev φ y := by
  classical
  have hS := isCartanLike_cartan hB
  set α := bil (cartan B) y x with hαdef
  set f := chain α y x with hfdef
  have hroots := chain_props hB hx.1 hy.1
  have hex : ∃ k, f k ∉ PosSys B φ := by
    by_contra hcon; push Not at hcon
    exact chain_not_allpos hB hw0 hP hx hy hne (by omega) hcon
      (pos_of_le hB hx hy (by omega) hxy.le)
  set K := Nat.find hex with hK
  have hKspec : f K ∉ PosSys B φ := Nat.find_spec hex
  have hbelow : ∀ k, k < K → f k ∈ PosSys B φ := fun k hk => by
    by_contra h; exact Nat.find_min hex hk h
  have hK0 : K ≠ 0 := fun h => hKspec (by rw [h]; exact hy)
  have hK1 : K ≠ 1 := fun h => hKspec (by rw [h]; exact hx)
  have hK2 : K ≠ 2 := fun h => hKspec (by rw [h]; exact hz)
  set N := K - 1 with hN
  have hNK : N + 1 = K := by omega
  set β1 := f N
  set β2 := -f (N + 1)
  have hβ1 : β1 ∈ PosSys B φ := hbelow N (by omega)
  have hβ2 : β2 ∈ PosSys B φ := by
    have hr : IsRealRoot (cartan B) (f (N + 1)) := (hroots (N + 1)).1
    refine ⟨hr.neg hS, ?_⟩
    rw [ev_neg]
    have hne0 := hgen _ hr
    have hnot : ¬ 0 < ev φ (f (N + 1)) := fun h => hKspec (by rw [← hNK]; exact ⟨hr, h⟩)
    push Not at hnot
    have := lt_of_le_of_ne hnot hne0
    linarith
  have hrec : ∀ k, f (k + 2) = α • f (k + 1) - f k := fun k => rfl
  have hexp : ∀ m, m + 1 ≤ N → f (N - m) = useq α (m + 1) • β1 + useq α m • β2 ∧
      f (N - (m + 1)) = useq α (m + 2) • β1 + useq α (m + 1) • β2 := by
    intro m
    induction m with
    | zero =>
      intro hm
      refine ⟨by simp [useq, β1], ?_⟩
      have e := hrec (N - 1)
      rw [show N - 1 + 2 = N + 1 by omega, show N - 1 + 1 = N by omega] at e
      show f (N - 1) = useq α 2 • β1 + useq α 1 • β2
      have hu2 : useq α 2 = α := by simp [useq]
      have hu1 : useq α 1 = 1 := rfl
      have e' : f (N - 1) = α • f N - f (N + 1) := by rw [e]; abel
      rw [hu2, hu1, e']; ext i; simp [β1, β2]; ring
    | succ m ih =>
      intro hm
      obtain ⟨h1, h2⟩ := ih (by omega)
      refine ⟨h2, ?_⟩
      have e := hrec (N - (m + 2))
      rw [show N - (m + 2) + 2 = N - m by omega, show N - (m + 2) + 1 = N - (m + 1) by omega,
        h1, h2] at e
      have e' : f (N - (m + 2)) = α • (useq α (m + 2) • β1 + useq α (m + 1) • β2) -
          (useq α (m + 1) • β1 + useq α m • β2) := by
        rw [e]; abel
      rw [show N - (m + 1 + 1) = N - (m + 2) by omega, e']
      have hu3 : useq α (m + 1 + 2) = α * useq α (m + 2) - useq α (m + 1) := rfl
      have hu2 : useq α (m + 2) = α * useq α (m + 1) - useq α m := rfl
      rw [hu3]
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hu2]; ring
  have hev : ∀ m, m + 1 ≤ N →
      ev φ (f (N - (m + 1))) = useq α (m + 2) * ev φ β1 + useq α (m + 1) * ev φ β2 := by
    intro m hm
    rw [(hexp m hm).2, ev_add, ev_smul, ev_smul]
  have hy' : ev φ y = useq α (N + 1) * ev φ β1 + useq α N * ev φ β2 := by
    have := hev (N - 1) (by omega)
    rw [show N - (N - 1 + 1) = 0 by omega, show N - 1 + 2 = N + 1 by omega,
      show N - 1 + 1 = N by omega] at this
    exact this
  have hz' : ev φ (α • x - y) = useq α (N - 1) * ev φ β1 + useq α (N - 2) * ev φ β2 := by
    have e := (hexp (N - 2) (by omega)).1
    rw [show N - (N - 2) = 2 by omega, show N - 2 + 1 = N - 1 by omega] at e
    rw [show α • x - y = f 2 from rfl, e, ev_add, ev_smul, ev_smul]
  obtain ⟨u1, u2⟩ := useq_mono hα (N - 2)
  obtain ⟨u3, u4⟩ := useq_mono hα (N - 1)
  obtain ⟨u5, u6⟩ := useq_mono hα N
  rw [show N - 2 + 1 = N - 1 by omega] at u2
  rw [show N - 1 + 1 = N by omega] at u4
  have h1 := hβ1.2; have h2 := hβ2.2
  have c1 : (4 * useq α (N - 1) : ℝ) ≤ useq α (N + 1) := by exact_mod_cast (by omega : 4 * useq α (N - 1) ≤ useq α (N + 1))
  have c2 : (4 * useq α (N - 2) : ℝ) ≤ useq α N := by exact_mod_cast (by omega : 4 * useq α (N - 2) ≤ useq α N)
  rw [hy', hz']
  nlinarith

end Chain

end Accel

end QuiverMutation
