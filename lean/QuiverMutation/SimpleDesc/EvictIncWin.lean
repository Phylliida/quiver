import QuiverMutation.SimpleDesc.EvictIncPlay
import QuiverMutation.SimpleDesc.EvictIncConsec
import QuiverMutation.SimpleDesc.EvictSeg

/-!
# LEVICT §7, Lemma 7.6(c): the box bound along a positive play

The tracked block `C` (an affine block of `S`, marks `δC`), its functional `qW c C W` (pairings with the target)
and the box bound `BoxLe (GJ c C) δC (qW c C W) M` of `EvictIncLarge.lean`:
* `box_fire_ctx`: a positive firing at `k ∈ S` keeps the bound, raised by the level loss (inside `C` it is a
  firing of the block, `boxLe_fire`; outside it adds the nonnegative vector `−p_k G_{k·}`, `boxLe_add`);
* `lev_playC`, `box_playC`: along a positive play the level does not increase and the bound
  `M + evG(after) − evG(before)` holds (when the final level is `≥ 0`).
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase UGFinite Affine EvictInc

variable {n : ℕ}

set_option linter.unusedSectionVars false

section CtxBox

variable {c : Ctx n} {C : Finset (Fin n)} {δC : C → ℤ}

lemma evG_add_left {ι : Type*} [Fintype ι] (q q' z : ι → ℤ) : evG (q + q') z = evG q z + evG q' z := by
  simp only [evG, Pi.add_apply, smul_add, sum_add_distrib]

lemma qW_fire_out (W : Vec n) (k : Fin n) :
    qW c C (c.fire W k) = qW c C W + fun a : C => -(c.p W k) * c.G k a := by
  funext a; simp only [qW, Pi.add_apply, p_fire]; ring

/-- One positive firing at a label of `S`. -/
theorem box_fire_ctx (hc : CtxOK c) (hCS : ∀ l ∈ C, c.inS l) (hAD : AffData (GJ c C) δC) {W : Vec n} {k : Fin n}
    (hk : c.inS k) (hp : 0 < c.p W k) {M : ℤ} (hb : BoxLe (GJ c C) δC (qW c C W) M)
    (hlev : evG (qW c C (c.fire W k)) δC ≤ 0) :
    BoxLe (GJ c C) δC (qW c C (c.fire W k)) (M + evG (qW c C (c.fire W k)) δC - evG (qW c C W) δC) ∧
      evG (qW c C W) δC ≤ evG (qW c C (c.fire W k)) δC := by
  by_cases hkC : k ∈ C
  · have hq : qW c C (c.fire W k) = fireG (GJ c C) (qW c C W) ⟨k, hkC⟩ := qW_fire c C W hkC c.gsym
    have he : evG (qW c C (c.fire W k)) δC = evG (qW c C W) δC := by rw [hq, evG_fire_delta hAD]
    rw [he, add_sub_cancel_right]
    refine ⟨?_, le_rfl⟩
    rw [hq]
    exact boxLe_fire hAD (by simpa [qW] using hp) (by rw [← he]; exact hlev) hb
  · set e : C → ℤ := fun a => -(c.p W k) * c.G k a
    have he0 : ∀ a, 0 ≤ e a := fun a => by
      have : c.G k a ≤ 0 := hc.obt k a hk (hCS a a.2) (fun h => hkC (h ▸ a.2))
      simp only [e]; nlinarith
    have hq : qW c C (c.fire W k) = qW c C W + e := qW_fire_out W k
    have hev : evG (qW c C (c.fire W k)) δC = evG (qW c C W) δC + evG e δC := by rw [hq, evG_add_left]
    have he1 : 0 ≤ evG e δC := sum_nonneg fun a _ => by
      simp only [smul_eq_mul]; exact mul_nonneg (hAD.pos a).le (he0 a)
    refine ⟨?_, by linarith⟩
    rw [hev, hq, show M + (evG (qW c C W) δC + evG e δC) - evG (qW c C W) δC = M + evG e δC by ring]
    exact boxLe_add he0 hb

/-- Along a positive play the level does not increase. -/
lemma lev_playC (hc : CtxOK c) (hCS : ∀ l ∈ C, c.inS l) (hAD : AffData (GJ c C) δC) :
    ∀ (ks : List (Fin n)) (W W' : Vec n), PlayC c W ks W' → evG (qW c C W) δC ≤ evG (qW c C W') δC
  | [], W, W', h => by simp only [PlayC] at h; rw [h]
  | k :: ks, W, W', h => by
    obtain ⟨hk, hp, h'⟩ := h
    have h1 := lev_playC hc hCS hAD ks _ _ h'
    have h2 : evG (qW c C W) δC ≤ evG (qW c C (c.fire W k)) δC := by
      by_cases hkC : k ∈ C
      · rw [qW_fire c C W hkC c.gsym, evG_fire_delta hAD]
      · rw [qW_fire_out W k, evG_add_left]
        have : 0 ≤ evG (fun a : C => -(c.p W k) * c.G k a) δC := sum_nonneg fun a _ => by
          have : c.G k a ≤ 0 := hc.obt k a hk (hCS a a.2) (fun h => hkC (h ▸ a.2))
          simp only [smul_eq_mul]; exact mul_nonneg (hAD.pos a).le (by nlinarith)
        linarith
    linarith

/-- **The box bound along a positive play.** -/
theorem box_playC (hc : CtxOK c) (hCS : ∀ l ∈ C, c.inS l) (hAD : AffData (GJ c C) δC) :
    ∀ (ks : List (Fin n)) (W W' : Vec n) (M : ℤ), PlayC c W ks W' → BoxLe (GJ c C) δC (qW c C W) M →
      evG (qW c C W') δC ≤ 0 →
      BoxLe (GJ c C) δC (qW c C W') (M + evG (qW c C W') δC - evG (qW c C W) δC)
  | [], W, W', M, h, hb, _ => by simp only [PlayC] at h; rw [h, add_sub_cancel_right]; exact hb
  | k :: ks, W, W', M, h, hb, hlev => by
    obtain ⟨hk, hp, h'⟩ := h
    have hmono := lev_playC hc hCS hAD ks _ _ h'
    obtain ⟨hb1, -⟩ := box_fire_ctx hc hCS hAD hk hp hb (le_trans hmono hlev)
    have := box_playC hc hCS hAD ks _ _ _ h' hb1 hlev
    convert this using 1; ring

end CtxBox

/-! ### Inside one call -/

section CallWin

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Mt : Mat n} {c : Ctx n}
  (hF : FInv U h₀ c.E c.h Mt) {x₀ : Fin n} (hc : choosePair c.E c.h = some (x₀, c.y))
  {F : EvFuel} (hcall : ∃ j, c.inS j ∧ 0 < c.p 0 j)
include hU hF hc hcall

/-- **The box bound between two selection times of a call.** -/
theorem call_win {C : Finset (Fin n)} {δC : C → ℤ} (hCS : ∀ l ∈ C, c.inS l) (hAD : AffData (GJ c C) δC)
    (φ₁ : ℕ) : ∀ φ₂, φ₁ ≤ φ₂ → φ₂ ≤ c.nadm F →
      evG (qW c C (c.ewsq F φ₁)) δC ≤ evG (qW c C (c.ewsq F φ₂)) δC ∧
      ∀ M, BoxLe (GJ c C) δC (qW c C (c.ewsq F φ₁)) M → evG (qW c C (c.ewsq F φ₂)) δC ≤ 0 →
        BoxLe (GJ c C) δC (qW c C (c.ewsq F φ₂))
          (M + evG (qW c C (c.ewsq F φ₂)) δC - evG (qW c C (c.ewsq F φ₁)) δC) := by
  have hcO := ctxOK_of_frame hU hF hc
  intro φ₂ h12
  induction φ₂, h12 using Nat.le_induction with
  | base => intro _; exact ⟨le_rfl, fun M hb _ => by rw [add_sub_cancel_right]; exact hb⟩
  | succ φ hφ ih =>
    intro hN
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hI := ci_esq (F := F) hU hF hc hcall φ (by omega)
    obtain ⟨ks, hks⟩ := adm_play hU hF hc hI (esq_next c F (show φ < c.nadm F by omega))
    have hm := lev_playC hcO hCS hAD ks _ _ hks
    refine ⟨le_trans ih1 hm, fun M hb hlev => ?_⟩
    have h1 := ih2 M hb (le_trans hm hlev)
    have h2 := box_playC hcO hCS hAD ks _ _ _ hks h1 hlev
    convert h2 using 1; simp only [Ctx.ewsq, Ctx.esq]; ring

end CallWin

/-! ### Along the run -/

section RunWin

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : EvFuel} {s : OSt n}

/-- The frame-free functional of a ghost vector on the block `C` (columns at `τ₀`). -/
def psiB (U : Mat n) (F : EvFuel) (s : OSt n) (τ₀ : ℕ) (C : Finset (Fin n)) (u : Vec n) : C → ℤ :=
  fun a => bil (U + Uᵀ) (col (etraj F s τ₀).Mt a) u

variable (hr : ERunOK U h₀ P F s)
include hr

/-- A call on `ℓ` that writes without an `ℓ`-drop writes its last selection state. -/
lemma nodrop_col {τ : ℕ} {ℓ : Fin n} (hC : ECallAt F s τ) (hy : (ectxAt F s τ).y = ℓ)
    (hN : EIsNext F (etraj F s τ)) (hnd : ¬ ELDrop F s ℓ τ) :
    col (etraj F s (τ + 1)).Mt ℓ = exi F s ℓ τ ((ectxAt F s τ).nadm F) := by
  obtain ⟨x, hc, hF, hcall⟩ := ecallAt_data hr hC
  obtain ⟨ε, hW, hMt, -, hQC⟩ := ewend_facts hr hC hN
  obtain ⟨-, Wp, -, -, -, -, -, -, hlast⟩ := end_spec hr.hU hr.hV hF hc hcall hW
  set c := ectxAt F s τ
  set W := c.ewend F
  have hcol : col (etraj F s (τ + 1)).Mt ℓ = ε • ((etraj F s τ).Mt *ᵥ (ev ℓ - W)) := by
    rw [hMt, col_colOp_mul, if_pos hy.symm, mulVec_smul, hy]
  have hht : (etraj F s (τ + 1)).h ℓ = ε * c.ht W := by
    rw [← eh_colAt hr, hcol, dotProduct_smul, dotProduct_mulVec, ← (hr.finv τ).hh, smul_eq_mul]
    congr 1
    rw [← hy]; simp [Ctx.ht, dotProduct_sub, ev]; rfl
  have hH : c.H = (etraj F s τ).h ℓ := by rw [← hy]; rfl
  have hdrop : ε = -1 ∨ (0 < c.ht W ∧ 32 * c.ht W ≤ 31 * c.H) → ELDrop F s ℓ τ := by
    intro hcase
    have hlt : (etraj F s (τ + 1)).h ℓ < (etraj F s τ).h ℓ ∧
        32 * (etraj F s (τ + 1)).h ℓ ≤ 31 * (etraj F s τ).h ℓ := by
      rw [hht, ← hH]
      have hHp := (ctxOK_of_frame hr.hU hF hc).Hpos
      rcases hQC.2.2 with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2, -⟩
      · constructor <;> omega
      · constructor <;> omega
      · rcases hcase with h | h
        · norm_num at h
        · omega
    refine ⟨fun e => ?_, hlt.2⟩
    have : (etraj F s (τ + 1)).h ℓ = (etraj F s τ).h ℓ := by rw [← eh_colAt hr, e, eh_colAt hr]
    omega
  rcases hQC.2.2 with ⟨rfl, -⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, -, -⟩
  · exact absurd (hdrop (Or.inl rfl)) hnd
  · exact absurd (hdrop (Or.inr ⟨h1, h2⟩)) hnd
  · rw [hcol, one_smul, hlast ⟨rfl, h1⟩]; rfl

omit hr in
lemma surv_cols {τ₀ τ : ℕ} {ℓ : Fin n} {C : Finset (Fin n)} (hτ : τ₀ ≤ τ) (hs : ESurv F s ℓ C τ₀ τ) :
    ∀ a ∈ C, col (etraj F s τ).Mt a = col (etraj F s τ₀).Mt a ∧
      (τ₀ < τ → 2 * (etraj F s τ).h a ≤ (etraj F s τ).h ℓ) := by
  induction τ, hτ using Nat.le_induction with
  | base => exact fun a _ => ⟨rfl, fun h => absurd h (lt_irrefl _)⟩
  | succ τ hτ ih =>
    intro a ha
    obtain ⟨h1, h2⟩ := hs τ hτ (by omega) a ha
    exact ⟨h1.trans (ih (hs.mono (by omega)) a ha).1, fun _ => h2⟩

/-- The tracked block at a later call on `ℓ` while it survives: inside `S`, same Gram matrix, and its functional
is the frame-free one of the tracked vector. -/
lemma blk_at {τ₀ τ : ℕ} {C : Finset (Fin n)} (hτ : τ₀ ≤ τ) (hs : ESurv F s (ectxAt F s τ₀).y C τ₀ τ)
    (hy : (ectxAt F s τ).y = (ectxAt F s τ₀).y) (hCS₀ : ∀ a ∈ C, (ectxAt F s τ₀).inS a) :
    (∀ a ∈ C, (ectxAt F s τ).inS a) ∧ GJ (ectxAt F s τ) C = GJ (ectxAt F s τ₀) C ∧
      ∀ W, qW (ectxAt F s τ) C W = psiB U F s τ₀ C ((etraj F s τ).Mt *ᵥ (ev (ectxAt F s τ₀).y - W)) := by
  have htr := surv_cols hτ hs
  have hcs : ∀ a ∈ C, (ectxAt F s τ).inS a := fun a ha => by
    rcases eq_or_lt_of_le hτ with rfl | hlt
    · exact hCS₀ a ha
    · unfold Ctx.inS Ctx.H; rw [hy]; exact (htr a ha).2 hlt
  refine ⟨hcs, ?_, fun W => ?_⟩
  · funext a b; simp only [GJ]
    rw [G_bil (hr.finv τ), G_bil (hr.finv τ₀), (htr a a.2).1, (htr b b.2).1]
  · funext a; simp only [qW, psiB]
    rw [p_eq hr.hU (hr.finv τ), (htr a a.2).1, hy]

/-- **The window of Lemma 7.6(c)**: from a selection time `(τ₀, φ₀)` to a later selection time `(τ₁, φ₁)` of a
call on `ℓ`, with no `ℓ`-drop and the block surviving, the level does not increase and the box bound holds. -/
theorem run_win {τ₀ φ₀ : ℕ} {C : Finset (Fin n)} {δC : C → ℤ} (hC₀ : ECallAt F s τ₀)
    (hφ₀ : φ₀ ≤ (ectxAt F s τ₀).nadm F) (hAD : AffData (GJ (ectxAt F s τ₀) C) δC)
    (hCS₀ : ∀ a ∈ C, (ectxAt F s τ₀).inS a) {τ₁ φ₁ : ℕ} (hC₁ : ECallAt F s τ₁)
    (hy₁ : (ectxAt F s τ₁).y = (ectxAt F s τ₀).y) (hφ₁ : φ₁ ≤ (ectxAt F s τ₁).nadm F)
    (hs : ESurv F s (ectxAt F s τ₀).y C τ₀ τ₁) (hnd : ENoDrop F s (ectxAt F s τ₀).y τ₀ τ₁)
    (hlex : τ₀ < τ₁ ∨ (τ₀ = τ₁ ∧ φ₀ ≤ φ₁)) :
    evG (psiB U F s τ₀ C (exi F s (ectxAt F s τ₀).y τ₀ φ₀)) δC ≤
        evG (psiB U F s τ₀ C (exi F s (ectxAt F s τ₀).y τ₁ φ₁)) δC ∧
      ∀ M, BoxLe (GJ (ectxAt F s τ₀) C) δC (psiB U F s τ₀ C (exi F s (ectxAt F s τ₀).y τ₀ φ₀)) M →
        evG (psiB U F s τ₀ C (exi F s (ectxAt F s τ₀).y τ₁ φ₁)) δC ≤ 0 →
        BoxLe (GJ (ectxAt F s τ₀) C) δC (psiB U F s τ₀ C (exi F s (ectxAt F s τ₀).y τ₁ φ₁))
          (M + evG (psiB U F s τ₀ C (exi F s (ectxAt F s τ₀).y τ₁ φ₁)) δC -
            evG (psiB U F s τ₀ C (exi F s (ectxAt F s τ₀).y τ₀ φ₀)) δC) := by
  set ℓ := (ectxAt F s τ₀).y with hℓ
  set ψ := psiB U F s τ₀ C
  set G₀ := GJ (ectxAt F s τ₀) C
  -- one call on `ℓ` within survival, in frame-free form
  have hcallW : ∀ τ, τ₀ ≤ τ → ECallAt F s τ → (ectxAt F s τ).y = ℓ → ESurv F s ℓ C τ₀ τ →
      ∀ a b, a ≤ b → b ≤ (ectxAt F s τ).nadm F →
        evG (ψ (exi F s ℓ τ a)) δC ≤ evG (ψ (exi F s ℓ τ b)) δC ∧
        ∀ M, BoxLe G₀ δC (ψ (exi F s ℓ τ a)) M → evG (ψ (exi F s ℓ τ b)) δC ≤ 0 →
          BoxLe G₀ δC (ψ (exi F s ℓ τ b)) (M + evG (ψ (exi F s ℓ τ b)) δC - evG (ψ (exi F s ℓ τ a)) δC) := by
    intro τ hτ hC hy hsv a b hab hb
    obtain ⟨x, hc, hF, hcall⟩ := ecallAt_data hr hC
    obtain ⟨hcs, hGJ, hq⟩ := blk_at hr hτ hsv hy hCS₀
    have hAD' : AffData (GJ (ectxAt F s τ) C) δC := by rw [hGJ]; exact hAD
    have hw := call_win hr.hU hF hc hcall hcs hAD' a b hab hb
    have e : ∀ φ, ψ (exi F s ℓ τ φ) = qW (ectxAt F s τ) C ((ectxAt F s τ).ewsq F φ) := fun φ => by
      rw [hq]; rfl
    simp only [e]
    rw [hGJ] at hw
    exact hw
  -- the column at the start of a call is the tracked vector at selection time `0`
  have hexi0 : ∀ τ, exi F s ℓ τ 0 = col (etraj F s τ).Mt ℓ := fun τ => by
    simp only [exi, show (ectxAt F s τ).ewsq F 0 = 0 from rfl, sub_zero, mulVec_ev]
  rcases hlex with hlt | ⟨rfl, hle⟩
  swap
  · exact hcallW τ₀ le_rfl hC₀ rfl (fun σ h1 h2 => absurd h2 (by omega)) φ₀ φ₁ hle hφ₁
  -- columns of `ℓ` at times `τ₀ < τ ≤ τ₁`
  have hcol : ∀ τ, τ₀ + 1 ≤ τ → τ ≤ τ₁ →
      evG (ψ (exi F s ℓ τ₀ φ₀)) δC ≤ evG (ψ (col (etraj F s τ).Mt ℓ)) δC ∧
      ∀ M, BoxLe G₀ δC (ψ (exi F s ℓ τ₀ φ₀)) M → evG (ψ (col (etraj F s τ).Mt ℓ)) δC ≤ 0 →
        BoxLe G₀ δC (ψ (col (etraj F s τ).Mt ℓ))
          (M + evG (ψ (col (etraj F s τ).Mt ℓ)) δC - evG (ψ (exi F s ℓ τ₀ φ₀)) δC) := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base =>
      intro hle
      have hN : EIsNext F (etraj F s τ₀) := hC₁.1 τ₀ (by omega)
      rw [nodrop_col hr hC₀ rfl hN (hnd τ₀ le_rfl (by omega))]
      exact hcallW τ₀ le_rfl hC₀ rfl (fun σ h1 h2 => absurd h2 (by omega)) φ₀ _ hφ₀ le_rfl
    | succ τ hτ ih =>
      intro hle
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hsv : ESurv F s ℓ C τ₀ τ := hs.mono (by omega)
      by_cases hcl : ECallAt F s τ ∧ (ectxAt F s τ).y = ℓ
      · have hN : EIsNext F (etraj F s τ) := hC₁.1 τ (by omega)
        rw [nodrop_col hr hcl.1 hcl.2 hN (hnd τ (by omega) (by omega))]
        obtain ⟨w1, w2⟩ := hcallW τ (by omega) hcl.1 hcl.2 hsv 0 _ (Nat.zero_le _) le_rfl
        rw [hexi0] at w1 w2
        refine ⟨le_trans ih1 w1, fun M hb hlev => ?_⟩
        have := w2 _ (ih2 M hb (le_trans w1 hlev)) hlev
        convert this using 1; ring
      · have hsame : col (etraj F s (τ + 1)).Mt ℓ = col (etraj F s τ).Mt ℓ := by
          by_cases hN : EIsNext F (etraj F s τ)
          · rcases ewrite_l hr (ealive_mono hC₁.1 (by omega)) hN ℓ with ⟨hCW, -⟩ | ⟨-, hc | hd⟩
            · exact absurd ⟨hCW.1, hCW.2.1⟩ hcl
            · exact hc
            · exact absurd hd (hnd τ (by omega) (by omega))
          · rw [show etraj F s (τ + 1) = etraj F s τ from eostep_of_not hN]
        rw [hsame]; exact ⟨ih1, ih2⟩
  obtain ⟨c1, c2⟩ := hcol τ₁ hlt le_rfl
  obtain ⟨w1, w2⟩ := hcallW τ₁ hlt.le hC₁ hy₁ hs 0 φ₁ (Nat.zero_le _) hφ₁
  rw [hexi0] at w1 w2
  refine ⟨le_trans c1 w1, fun M hb hlev => ?_⟩
  have := w2 _ (c2 M hb (le_trans w1 hlev)) hlev
  convert this using 1; ring

end RunWin

/-! ### Lemma 7.6(c) -/

section ConsecC

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : EvFuel} {s : OSt n} {B : ℕ}

lemma evG_qW_score (c : Ctx n) (C : Finset (Fin n)) (d W : Vec n) :
    evG (qW c C W) (fun a : C => d a) = score c C d W := by
  unfold evG score qW
  rw [← Finset.sum_coe_sort C (fun j => d j * c.p W j)]
  exact sum_congr rfl fun a _ => by simp [smul_eq_mul]

/-- **Lemma 7.6(c)**: two fold items of one segment with the same support: the level drops by a factor `> 16`. -/
theorem consec_c (hr : ERunOK U h₀ P F s) {R R' : ℕ × ℕ} (hR : R ∈ FIs F s B) (hR' : R' ∈ FIs F s B)
    (hy : (ectxAt F s R'.1).y = (ectxAt F s R.1).y) (hlex : R.1 < R'.1 ∨ (R.1 = R'.1 ∧ R.2 < R'.2))
    (hs : ESurv F s (ectxAt F s R.1).y (fK F s R) R.1 R'.1)
    (hnd : ENoDrop F s (ectxAt F s R.1).y R.1 R'.1) (hK : fK F s R' = fK F s R) :
    16 * fL F s R' < fL F s R := by
  classical
  obtain ⟨hw, hAD, ⟨o, ho, hdo⟩, -, hht, hL, -, hKS⟩ := fis_local hr hR
  obtain ⟨hw', hAD', ⟨o', ho', hdo'⟩, -, hht', hL', -, hKS'⟩ := fis_local hr hR'
  obtain ⟨hf, -, hlt⟩ := fis_fold hR
  obtain ⟨hf', -, hlt'⟩ := fis_fold hR'
  set C := fK F s R
  set δC : C → ℤ := fun a => fd F s R a
  have hle1 : R.1 ≤ R'.1 := by omega
  obtain ⟨hcs', hGJ', hq'⟩ := blk_at hr hle1 hs hy hKS
  obtain ⟨-, -, hq₀⟩ := blk_at hr (le_refl R.1) (fun σ h1 h2 => absurd h2 (by omega)) rfl hKS
  -- the marks of `R'` are those of `R`
  have hd : fd F s R' = fd F s R := by
    have hAD'' : AffData (GJ (ectxAt F s R'.1) C) (fun a => fd F s R' a) := by
      have := hAD'; rw [hK] at this; exact this
    have hm := marks_unique hAD hAD'' hGJ'.symm ⟨o, ho⟩ hdo ⟨o', hK ▸ ho'⟩ hdo'
    funext l
    by_cases hl : l ∈ C
    · exact (congr_fun hm ⟨l, hl⟩).symm
    · unfold fd Ctx.marks; rw [if_neg hl, if_neg (hK ▸ hl)]
  -- the start: after the fold of `R` the block is sorted, level `L`
  set ℓ := (ectxAt F s R.1).y
  obtain ⟨x₀, hc₀, hF₀, hcall₀⟩ := ecallAt_data hr hw.call
  have hI₀ := ci_esq hr.hU hF₀ hc₀ hcall₀ (R.2 + 1) hw.le
  have hA₀ : ((ectxAt F s R.1).esq F (R.2 + 1)).A =
      insert (entOf (ectxAt F s R.1) ((ectxAt F s R.1).esq F R.2))
        (fAb (ectxAt F s R.1) F ((ectxAt F s R.1).esq F R.2)).1 := by
    show (esqFrom _ F St.init (R.2 + 1)).A = _
    rw [esqFrom]; rw [show esqFrom (ectxAt F s R.1) F St.init R.2 = (ectxAt F s R.1).esq F R.2 from rfl, hf.sel]
  have hsorted : ∀ a : C, qW (ectxAt F s R.1) C ((ectxAt F s R.1).ewsq F (R.2 + 1)) a ≤ 0 := fun a => by
    have hCA : C ⊆ ((ectxAt F s R.1).esq F (R.2 + 1)).A := by
      rw [hA₀]; exact Phase.comp_subset _ _ (mem_insert_self _ _)
    exact hI₀.sorted a (hCA a.2)
  have hscore := fold_score hr.hU hF₀ hc₀ (ci_esq hr.hU hF₀ hc₀ hcall₀ R.2 hlt.le) hf
  have hev₀ : evG (qW (ectxAt F s R.1) C ((ectxAt F s R.1).ewsq F (R.2 + 1))) δC = -fL F s R := by
    rw [evG_qW_score]; exact hscore
  have hb₀ : BoxLe (GJ (ectxAt F s R.1) C) δC (qW (ectxAt F s R.1) C ((ectxAt F s R.1).ewsq F (R.2 + 1))) 0 :=
    boxLe_nonpos hsorted
  -- the window up to the selection time of `R'`
  have hexi : ∀ τ φ, exi F s ℓ τ φ = (etraj F s τ).Mt *ᵥ (ev ℓ - (ectxAt F s τ).ewsq F φ) := fun _ _ => rfl
  obtain ⟨wm, wb⟩ := run_win hr hw.call hw.le hAD hKS hw'.call hy (Nat.le_of_succ_le hw'.le) hs hnd
    (by rcases hlex with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, by omega⟩)
  -- (the frame-free functional is `qW` of the respective call)
  have hq1 : psiB U F s R.1 C (exi F s ℓ R'.1 R'.2) = qW (ectxAt F s R'.1) C ((ectxAt F s R'.1).ewsq F R'.2) := by
    rw [hq']; rfl
  have hq0 : psiB U F s R.1 C (exi F s ℓ R.1 (R.2 + 1)) =
      qW (ectxAt F s R.1) C ((ectxAt F s R.1).ewsq F (R.2 + 1)) := by rw [hq₀]; rfl
  rw [hq0, hq1] at wm
  have wb' := fun M hb hlev => (by
    have := wb M (by rw [hq0]; exact hb) (by rw [hq1]; exact hlev)
    rw [hq0, hq1] at this; exact this :
    BoxLe (GJ (ectxAt F s R.1) C) δC (qW (ectxAt F s R'.1) C ((ectxAt F s R'.1).ewsq F R'.2))
      (M + evG (qW (ectxAt F s R'.1) C ((ectxAt F s R'.1).ewsq F R'.2)) δC -
        evG (qW (ectxAt F s R.1) C ((ectxAt F s R.1).ewsq F (R.2 + 1))) δC))
  -- the entrant firing of `R'`
  set c' := ectxAt F s R'.1
  set st' := c'.esq F R'.2
  obtain ⟨x₁, hc₁, hF₁, hcall₁⟩ := ecallAt_data hr hw'.call
  have hcO₁ := ctxOK_of_frame hr.hU hF₁ hc₁
  obtain ⟨hxS, hpx⟩ : c'.inS (entOf c' st') ∧ 0 < c'.p st'.W (entOf c' st') :=
    entrant_spec c' st'.A (snapOf c' st') (srvOf st') st'.W hf'.ex
  have hADc' : AffData (GJ c' C) δC := by rw [hGJ']; exact hAD
  have hplay : PlayC c' st'.W [entOf c' st'] (fW1 c' st') := ⟨hxS, hpx, rfl⟩
  have hm1 := lev_playC hcO₁ hcs' hADc' _ _ _ hplay
  have hevR' : evG (qW c' C (fW1 c' st')) δC = -fL F s R' := by
    rw [evG_qW_score]
    unfold fL score Ctx.lev
    rw [hK, hd]; ring
  have hW₂ : c'.ewsq F R'.2 = st'.W := rfl
  rw [hW₂] at wm wb'
  have hlev2 : evG (qW c' C st'.W) δC ≤ 0 := by linarith
  have hb2 := wb' 0 hb₀ hlev2
  rw [hGJ'.symm] at hb2
  obtain ⟨hb3, -⟩ := box_fire_ctx hcO₁ hcs' hADc' hxS hpx hb2
    (show evG (qW c' C (fW1 c' st')) δC ≤ 0 by rw [hevR']; linarith)
  change BoxLe (GJ c' C) δC (qW c' C (fW1 c' st'))
    (0 + evG (qW c' C st'.W) δC - evG (qW (ectxAt F s R.1) C ((ectxAt F s R.1).ewsq F (R.2 + 1))) δC +
      evG (qW c' C (fW1 c' st')) δC - evG (qW c' C st'.W) δC) at hb3
  rw [hevR', hev₀] at hb3
  -- `box_norm` at `R'`
  have hlarge : IsLarge c' C (fd F s R) (fW1 c' st') := by
    have hl := hf'.large
    change IsLarge c' (fK F s R') (fd F s R') (fW1 c' st') at hl
    rw [hK, hd] at hl; exact hl
  have hlevR' : fL F s R' = c'.lev C (fd F s R) (fW1 c' st') := by unfold fL; rw [hK, hd]
  obtain ⟨hn1, hn2⟩ := node1_spec (c := c') (C := C) (d := fd F s R) ⟨o', hK ▸ ho', hd ▸ hdo'⟩
  obtain ⟨y, hyo, hy, hqf⟩ := cnorm_coords (c := c') (C := C) (d := fd F s R) hADc' hn1 (fW1 c' st')
  have hM : 0 ≤ fL F s R - fL F s R' := by linarith
  have hbn := box_norm hADc' (o := ⟨_, hn1⟩) hn2 (p := qW c' C (fW1 c' st')) (M := fL F s R - fL F s R') hM
    (by convert hb3 using 1; ring) (by rw [hevR']; linarith) hyo (fun a ha => hy a (fun h => ha (Subtype.ext h)))
  rw [hevR', hqf] at hbn
  unfold IsLarge at hlarge
  rw [← hlevR'] at hlarge
  have hl2 : ((256 * (C.card : ℚ) * ((fL F s R' : ℤ) : ℚ) ^ 2 : ℚ) : ℝ) < ((cnorm c' C (fd F s R) (fW1 c' st') : ℚ) : ℝ) := by
    exact_mod_cast hlarge
  push_cast at hl2
  rw [Fintype.card_coe] at hbn
  have hcard : (1 : ℝ) ≤ C.card := by exact_mod_cast (Finset.card_pos.2 ⟨o, ho⟩)
  have e1 : ((fL F s R - fL F s R' - -fL F s R' : ℤ) : ℝ) = (fL F s R : ℝ) := by push_cast; ring
  rw [e1] at hbn
  have hL0 : (0 : ℝ) < fL F s R := by exact_mod_cast hL
  have hL0' : (0 : ℝ) < fL F s R' := by exact_mod_cast hL'
  have key : 256 * ((fL F s R' : ℝ)) ^ 2 < ((fL F s R : ℝ)) ^ 2 := by nlinarith
  have : (16 * fL F s R' : ℝ) < fL F s R := by nlinarith
  exact_mod_cast this

end ConsecC

end QuiverMutation.SimpleDesc.Evict
