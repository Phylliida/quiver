import QuiverMutation.SimpleDesc.PhaseGrow
import QuiverMutation.AffClass.Bound
import QuiverMutation.UGPattern

/-!
# PHASE: dominant vectors of positive semidefinite sets (`PHASE-PROOF.md` §2, Lemmas 2.3–2.4, Cor. 2.5)

* `pd_top` (**Lemma 2.4**): a connected positive definite symmetric GCM has a dominant vector `θ` (`θ ≥ 1`,
  `Gθ ≥ 0`) with entries `≤ 6`. `θ` is a positive root of maximal coordinate sum; adjoining a node `o` joined by
  `−Gθ` gives an affine block with null vector `(θ, 1)` (`extG`), and `AffClass.affB_bound` bounds its marks.
* `psd_dom_gen`: every PSD set has a dominant vector with entries `≤ 6` (components: Lemma 2.4 or the affine mark
  bound).
* `psd_dom`, `growLoop_indef_psd` (**Corollary 2.5**): an `indef` report of the growth loop means the occupied set
  is not PSD.
* `affine_marks` (**Lemma 2.3**): a stabilized component with vanishing `Gb` is an affine block whose primitive
  null vector is `b`.
-/

namespace QuiverMutation.SimpleDesc.Phase

open Finset UGFinite

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℤ}

lemma gv_add' (G : Matrix ι ι ℤ) (x y : ι → ℤ) (j : ι) : gv G (x + y) j = gv G x j + gv G y j := by
  simp [gv, mul_add, Finset.sum_add_distrib]

/-- A positive root of maximal coordinate sum is dominant. -/
lemma exists_top (hG : GCM G) (hpd : PosDefZ G) (i₀ : ι) : ∃ θ ∈ S G, ∀ l, 0 ≤ gv G θ l := by
  classical
  have hfin := S_finite hG hpd
  obtain ⟨θ, hθ, hmax⟩ := hfin.toFinset.exists_max_image (fun v => ∑ i, v i)
    ⟨e i₀, hfin.mem_toFinset.2 (e_mem hG i₀)⟩
  rw [Set.Finite.mem_toFinset] at hθ
  refine ⟨θ, hθ, fun l => ?_⟩
  by_contra hneg
  push Not at hneg
  have hQ : Q G (θ + e l) (θ + e l) = 4 + 2 * gv G θ l := by
    rw [Q_add_self hG, hθ.2, Q_e_e hG, Q_symm hG θ (e l), Q_e_left]; unfold gv; ring
  have hne : θ + e l ≠ 0 := fun h => by
    have := congrFun h l
    have := hθ.1 l
    simp [e] at *; omega
  have h2 := two_le_Q hG hpd hne
  have hmem : θ + e l ∈ S G := ⟨fun i => by
    have := hθ.1 i
    simp only [Pi.add_apply, e, Pi.single_apply]; split_ifs <;> omega, by omega⟩
  have := hmax _ (hfin.mem_toFinset.2 hmem)
  have hs : ∑ i, (θ + e l) i = ∑ i, θ i + 1 := by simp [Finset.sum_add_distrib, e]
  omega

/-- A dominant positive root of a connected set has full support. -/
lemma top_pos (hG : GCM G) (hconn : CutConn G univ) {θ : ι → ℤ} (hθ : θ ∈ S G)
    (hdom : ∀ l, 0 ≤ gv G θ l) : ∀ i, 1 ≤ θ i := by
  classical
  set P := univ.filter (fun i => θ i ≠ 0) with hPdef
  have hPne : P.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have h0 : θ = 0 := funext fun i => by
      show θ i = 0
      by_contra hi
      have : i ∈ P := by simp [P, hi]
      rw [h] at this; simp at this
    have := hθ.2; rw [h0] at this; simp [Q] at this
  by_cases hPu : P = univ
  · intro i
    have : i ∈ P := hPu ▸ mem_univ i
    simp only [P, mem_filter, mem_univ, true_and] at this
    have := hθ.1 i; omega
  · exfalso
    obtain ⟨j, hjP, l, hl, hjl⟩ := hconn P (subset_univ _) hPne hPu
    have hθl : θ l = 0 := by simpa [P] using hl
    have hθj : 1 ≤ θ j := by
      simp only [P, mem_filter, mem_univ, true_and] at hjP; have := hθ.1 j; omega
    have hlj : l ≠ j := fun e => by subst e; omega
    have hGlj : G l j ≤ -1 := by
      have h1 := hG.off l j hlj
      have h2 : G l j ≠ 0 := by rw [hG.symm]; exact hjl
      omega
    have hsum : gv G θ l ≤ G l j * θ j := by
      unfold gv
      rw [← add_sum_erase _ _ (mem_univ j)]
      have : ∑ c ∈ univ.erase j, G l c * θ c ≤ 0 := sum_nonpos fun c _ => by
        by_cases hcl : c = l
        · rw [hcl, hθl, mul_zero]
        · exact mul_nonpos_of_nonpos_of_nonneg (hG.off l c (Ne.symm hcl)) (hθ.1 c)
      linarith
    have := hdom l
    nlinarith

/-- The extension of `G` by a node `o = none` joined by `−Gθ`. -/
def extG (G : Matrix ι ι ℤ) (θ : ι → ℤ) : Matrix (Option ι) (Option ι) ℤ := fun a b =>
  match a, b with
  | none, none => 2
  | none, some l => -gv G θ l
  | some l, none => -gv G θ l
  | some a, some b => G a b

/-- The vector `(θ, 1)`. -/
def extθ (θ : ι → ℤ) : Option ι → ℤ := fun a => a.elim 1 θ

lemma gcm_extG (hG : GCM G) {θ : ι → ℤ} (hdom : ∀ l, 0 ≤ gv G θ l) : GCM (extG G θ) := by
  refine ⟨fun a => ?_, fun a b hab => ?_, fun a b => ?_⟩
  · rcases a with _ | a <;> simp [extG, hG.diag]
  · rcases a with _ | a <;> rcases b with _ | b
    · exact absurd rfl hab
    · simpa [extG] using hdom b
    · simpa [extG] using hdom a
    · exact hG.off a b (fun h => hab (by rw [h]))
  · rcases a with _ | a <;> rcases b with _ | b <;> simp [extG, hG.symm]

lemma gv_extG_some (θ' : ι → ℤ) (v : Option ι → ℤ) (a : ι) :
    gv (extG G θ') v (some a) = -gv G θ' a * v none + ∑ l, G a l * v (some l) := by
  unfold gv; rw [Fintype.sum_option]; rfl

lemma gv_extG_none (v : Option ι → ℤ) (θ' : ι → ℤ) :
    gv (extG G θ') v none = 2 * v none + ∑ l, -gv G θ' l * v (some l) := by
  unfold gv; rw [Fintype.sum_option]; rfl

lemma affB_extG (hG : GCM G) (hpd : PosDefZ G) (hconn : CutConn G univ) {θ : ι → ℤ} (hθ : θ ∈ S G)
    (hdom : ∀ l, 0 ≤ gv G θ l) : AffB (extG G θ) univ (extθ θ) := by
  classical
  have hpos := top_pos hG hconn hθ hdom
  have hG' := gcm_extG hG hdom
  have hnull : ∀ j, gv (extG G θ) (extθ θ) j = 0 := by
    intro j
    rcases j with _ | a
    · rw [gv_extG_none]
      have h2 := hθ.2
      rw [Q_eq_sum_gv hG] at h2
      simp only [extθ, Option.elim]
      have : ∑ l, -gv G θ l * θ l = -∑ l, θ l * gv G θ l := by
        rw [← Finset.sum_neg_distrib]; exact sum_congr rfl fun l _ => by ring
      rw [this, h2]; ring
    · rw [gv_extG_some θ (extθ θ) a]
      simp only [extθ, Option.elim]
      unfold gv; ring
  -- some label is adjacent to `o`
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, 0 < gv G θ l₀ := by
    by_contra h
    push Not at h
    have h2 := hθ.2
    rw [Q_eq_sum_gv hG] at h2
    have : ∑ l, θ l * gv G θ l = 0 :=
      sum_eq_zero fun l _ => by rw [le_antisymm (h l) (hdom l), mul_zero]
    omega
  refine ⟨?_, ?_, fun c hc => absurd (mem_univ c) hc, fun c _ => ?_, fun j _ => hnull j, ?_⟩
  · -- connected
    intro B _ hB hBu
    set B' : Finset ι := univ.filter (fun l => some l ∈ B)
    by_cases h0 : B' = ∅
    · have hnone : none ∈ B := by
        obtain ⟨x, hx⟩ := hB
        rcases x with _ | x
        · exact hx
        · have : x ∈ B' := by simp [B', hx]
          rw [h0] at this; simp at this
      have hl₀B : some l₀ ∉ B := fun h => by
        have : l₀ ∈ B' := by simp [B', h]
        rw [h0] at this; simp at this
      exact ⟨none, hnone, some l₀, by simp [hl₀B], by simp [extG]; omega⟩
    · by_cases hu : B' = univ
      · have hnone : none ∉ B := by
          intro h; apply hBu; ext x
          rcases x with _ | x
          · simp [h]
          · have : x ∈ B' := hu ▸ mem_univ x
            simp [B'] at this; simp [this]
        have hl₀B : some l₀ ∈ B := by
          have : l₀ ∈ B' := hu ▸ mem_univ l₀
          simpa [B'] using this
        exact ⟨some l₀, hl₀B, none, by simp [hnone], by simp [extG]; omega⟩
      · obtain ⟨j, hj, l, hl, hjl⟩ := hconn B' (subset_univ _) (nonempty_iff_ne_empty.2 h0) hu
        refine ⟨some j, by simpa [B'] using hj, some l, by simpa [B'] using hl, ?_⟩
        simpa [extG] using hjl
  · -- PSD
    have := UGPattern.psd_of_u (K := univ) hG' (extθ θ)
      (fun a _ => by rcases a with _ | a <;> simp [extθ]; exact hpos a)
      (fun a _ => by have := hnull a; unfold gv at this; rw [this])
    exact fun x hx => this x hx
  · rcases c with _ | c <;> simp [extθ]; have := hpos c; omega
  · -- primitive
    intro v _ hv
    refine ⟨v none, ?_⟩
    set w : ι → ℤ := fun l => v (some l) - v none * θ l
    have hw : ∀ a, gv G w a = 0 := by
      intro a
      have h1 := hv (some a) (mem_univ _)
      have : gv G w a = gv (extG G θ) v (some a) := by
        rw [gv_extG_some θ v a]
        simp only [w, gv]
        rw [show ∑ c, G a c * (v (some c) - v none * θ c) = ∑ c, G a c * v (some c) - v none * ∑ c, G a c * θ c
          by rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact sum_congr rfl fun c _ => by ring]
        ring
      rw [this]; exact h1
    have hw0 : w = 0 := by
      by_contra hne
      have := hpd w hne
      rw [Q_eq_sum_gv hG] at this
      simp [hw] at this
    funext x
    rcases x with _ | x
    · simp [extθ]
    · have := congrFun hw0 x
      simp only [w, Pi.zero_apply] at this
      simp [extθ]; linarith

/-- **Lemma 2.4.** A connected positive definite symmetric GCM has a dominant vector with entries `≤ 6`. -/
lemma pd_top (hG : GCM G) (hpd : PosDefZ G) (hconn : CutConn G univ) (i₀ : ι) :
    ∃ θ : ι → ℤ, (∀ i, 1 ≤ θ i) ∧ (∀ i, 0 ≤ gv G θ i) ∧ ∀ i, θ i ≤ 6 := by
  obtain ⟨θ, hθ, hdom⟩ := exists_top hG hpd i₀
  have hb := (AffClass.affB_bound (gcm_extG hG hdom) (affB_extG hG hpd hconn hθ hdom) univ_nonempty).2
  exact ⟨θ, top_pos hG hconn hθ hdom, hdom, fun i => hb (some i)⟩

lemma sum_sub_coe (C : Finset ι) (f : ι → ℤ) (hf : ∀ i, i ∉ C → f i = 0) : ∑ i, f i = ∑ a : C, f a := by
  rw [Finset.sum_coe_sort C f]; exact (Finset.sum_subset (subset_univ C) fun i _ hi => hf i hi).symm

/-- A connected PSD set has a dominant vector with entries `≤ 6`. -/
lemma conn_dom (hG : GCM G) {C : Finset ι} (hC : CutConn G C) (hne : C.Nonempty) (hpsd : PSDJ G C) :
    ∃ D : ι → ℤ, (∀ l ∈ C, 1 ≤ D l) ∧ (∀ l, l ∉ C → D l = 0) ∧ (∀ l ∈ C, 0 ≤ gv G D l) ∧
      ∀ l, D l ≤ 6 := by
  classical
  by_cases hpd : PDon G C
  · let G' : Matrix C C ℤ := fun a b => G a b
    have hG' : GCM G' := ⟨fun a => hG.diag a, fun a b h => hG.off a b (fun e => h (Subtype.ext e)),
      fun a b => hG.symm a b⟩
    let ext : (C → ℤ) → ι → ℤ := fun x l => if h : l ∈ C then x ⟨l, h⟩ else 0
    have hext : ∀ (x : C → ℤ) (a : C), ext x a = x a := fun x a => by simp [ext, a.2]
    have hext0 : ∀ (x : C → ℤ) l, l ∉ C → ext x l = 0 := fun x l hl => by simp [ext, hl]
    have hgv : ∀ (x : C → ℤ) (a : C), gv G' x a = gv G (ext x) a := fun x a => by
      unfold gv
      rw [sum_sub_coe C _ (fun j hj => by rw [hext0 x j hj, mul_zero])]
      exact sum_congr rfl fun b _ => by rw [hext]
    have hQ : ∀ x : C → ℤ, Q G' x x = Q G (ext x) (ext x) := fun x => by
      rw [Q_eq_sum_gv hG', Q_eq_sum_gv hG]
      rw [sum_sub_coe C _ (fun j hj => by rw [hext0 x j hj, zero_mul])]
      exact sum_congr rfl fun a _ => by rw [hext, hgv]
    have hpd' : PosDefZ G' := fun x hx => by
      rw [hQ]
      refine hpd _ (fun l hl => hext0 x l hl) (fun h => hx ?_)
      funext a; have := congrFun h a; rwa [hext] at this
    have hconn' : CutConn G' univ := by
      intro B _ hB hBu
      obtain ⟨a, ha⟩ : ∃ a, a ∉ B := by
        by_contra h; push Not at h; exact hBu (eq_univ_of_forall h)
      have hB'C : B.map (Function.Embedding.subtype _) ⊆ C := fun x hx => by
        obtain ⟨a, -, rfl⟩ := mem_map.1 hx; exact a.2
      have hB'u : B.map (Function.Embedding.subtype _) ≠ C := fun h => by
        have : (a : ι) ∈ B.map (Function.Embedding.subtype _) := by rw [h]; exact a.2
        obtain ⟨a', ha', he⟩ := mem_map.1 this
        exact ha (by rwa [← Subtype.ext he])
      obtain ⟨j, hj, l, hl, hjl⟩ := hC _ hB'C (hB.map) hB'u
      obtain ⟨j', hj', rfl⟩ := mem_map.1 hj
      rw [mem_sdiff] at hl
      refine ⟨j', hj', ⟨l, hl.1⟩, ?_, hjl⟩
      simp only [mem_sdiff, mem_univ, true_and]
      exact fun h => hl.2 (mem_map.2 ⟨_, h, rfl⟩)
    obtain ⟨θ, h1, h2, h6⟩ := pd_top hG' hpd' hconn' ⟨hne.choose, hne.choose_spec⟩
    refine ⟨ext θ, fun l hl => ?_, hext0 θ, fun l hl => ?_, fun l => ?_⟩
    · have := hext θ ⟨l, hl⟩; simp only at this; rw [this]; exact h1 _
    · have := hgv θ ⟨l, hl⟩; simp only at this; rw [← this]; exact h2 _
    · by_cases hl : l ∈ C
      · have := hext θ ⟨l, hl⟩; simp only at this; rw [this]; exact h6 _
      · rw [hext0 θ l hl]; norm_num
  · obtain ⟨d, hd⟩ := exists_affB hG hC hpsd hpd
    have hb := (AffClass.affB_bound hG hd hne).2
    exact ⟨d, fun l hl => by have := hd.pos l hl; omega, hd.supp, fun l hl => (hd.null l hl).ge, hb⟩

/-- **Every PSD set has a dominant vector with entries `≤ 6`** (components: Lemma 2.4 or the affine marks). -/
lemma psd_dom_gen (hG : GCM G) : ∀ (A : Finset ι), PSDJ G A →
    ∃ D : ι → ℤ, (∀ l ∈ A, 1 ≤ D l) ∧ (∀ l, l ∉ A → D l = 0) ∧ (∀ l ∈ A, 0 ≤ gv G D l) ∧
      ∀ l, D l ≤ 6 := by
  classical
  intro A
  induction A using Finset.strongInduction with
  | H A ih =>
    intro hpsd
    rcases A.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · exact ⟨0, by simp, by simp, by simp, by simp⟩
    set C := SimpleDesc.comp G A i
    have hCA : C ⊆ A := SimpleDesc.comp_subset G A i
    have hiC : i ∈ C := SimpleDesc.mem_comp_self hi
    have hlt : A \ C ⊂ A := by
      refine ⟨sdiff_subset, fun h => ?_⟩
      have := h hi; simp [hiC] at this
    obtain ⟨D₂, h21, h20, h2g, h26⟩ := ih (A \ C) hlt
      (fun x hx => hpsd x (fun c hc => hx c (fun h => hc (sdiff_subset h))))
    obtain ⟨D₁, h11, h10, h1g, h16⟩ := conn_dom hG (SimpleDesc.comp_cutConn hG.symm A i) ⟨i, hiC⟩
      (fun x hx => hpsd x (fun c hc => hx c (fun h => hc (hCA h))))
    -- no edges between `C` and `A \ C`
    have hsep : ∀ l ∈ C, ∀ m ∈ A \ C, G l m = 0 := by
      intro l hl m hm
      by_contra hne
      exact (mem_sdiff.1 hm).2 (SimpleDesc.comp_closed hl (mem_sdiff.1 hm).1 hne)
    have hg2 : ∀ l ∈ C, gv G D₂ l = 0 := fun l hl => sum_eq_zero fun m _ => by
      by_cases hm : m ∈ A \ C
      · rw [hsep l hl m hm, zero_mul]
      · rw [h20 m hm, mul_zero]
    have hg1 : ∀ l ∈ A \ C, gv G D₁ l = 0 := fun l hl => sum_eq_zero fun m _ => by
      by_cases hm : m ∈ C
      · rw [hG.symm, hsep m hm l hl, zero_mul]
      · rw [h10 m hm, mul_zero]
    refine ⟨D₁ + D₂, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, fun l => ?_⟩
    · by_cases hlC : l ∈ C
      · have := h11 l hlC; have := h21 l; have : D₂ l = 0 := h20 l (by simp [hlC]); simp only [Pi.add_apply]
        omega
      · have := h21 l (by simp [hl, hlC]); have := h10 l hlC; simp only [Pi.add_apply]; omega
    · simp only [Pi.add_apply, h10 l (fun h => hl (hCA h)), h20 l (fun h => hl (sdiff_subset h))]; rfl
    · rw [gv_add']
      by_cases hlC : l ∈ C
      · rw [hg2 l hlC]; have := h1g l hlC; omega
      · have hl' : l ∈ A \ C := by simp [hl, hlC]
        rw [hg1 l hl']; have := h2g l hl'; omega
    · simp only [Pi.add_apply]
      by_cases hlC : l ∈ C
      · rw [h20 l (by simp [hlC])]; have := h16 l; omega
      · rw [h10 l hlC]; have := h26 l; omega

end General

/-! ### The Phase setting -/

variable {n : ℕ}

/-- `G` on `A`, completed to a symmetric GCM (identity Cartan block off `A`). -/
def gcmOn (G : Mat n) (A : Finset (Fin n)) : Mat n := fun l m =>
  if l ∈ A ∧ m ∈ A then G l m else if l = m then 2 else 0

lemma gcm_gcmOn {G : Mat n} {A : Finset (Fin n)} (hsym : ∀ a b, G a b = G b a) (hdiag : ∀ l ∈ A, G l l = 2)
    (hob : Obt G A) : GCM (gcmOn G A) := by
  refine ⟨fun a => ?_, fun a b hab => ?_, fun a b => ?_⟩
  · unfold gcmOn
    by_cases h : a ∈ A ∧ a ∈ A
    · rw [if_pos h]; exact hdiag a h.1
    · rw [if_neg h, if_pos rfl]
  · unfold gcmOn
    by_cases h : a ∈ A ∧ b ∈ A
    · rw [if_pos h]; exact hob a h.1 b h.2 hab
    · rw [if_neg h, if_neg hab]
  · unfold gcmOn
    by_cases h : a ∈ A ∧ b ∈ A
    · rw [if_pos h, if_pos ⟨h.2, h.1⟩, hsym]
    · have h' : ¬ (b ∈ A ∧ a ∈ A) := fun h' => h ⟨h'.2, h'.1⟩
      rw [if_neg h, if_neg h']
      by_cases hab : a = b
      · subst hab; rfl
      · rw [if_neg hab, if_neg (Ne.symm hab)]

lemma Q_gcmOn (G : Mat n) (A : Finset (Fin n)) {x : Vec n} (hx : ∀ l, l ∉ A → x l = 0) :
    Q (gcmOn G A) x x = Q G x x := by
  unfold Q
  refine sum_congr rfl fun l _ => sum_congr rfl fun m _ => ?_
  unfold gcmOn
  by_cases h : l ∈ A ∧ m ∈ A
  · rw [if_pos h]
  · rw [if_neg h]
    rcases not_and_or.1 h with h | h
    · rw [hx l h]; ring
    · rw [hx m h]; ring

lemma gv_gcmOn (G : Mat n) (A : Finset (Fin n)) {x : Vec n} (hx : ∀ l, l ∉ A → x l = 0) {l : Fin n}
    (hl : l ∈ A) : gv (gcmOn G A) x l = gb G x l := by
  unfold gv gb
  refine sum_congr rfl fun m _ => ?_
  unfold gcmOn
  by_cases hm : m ∈ A
  · rw [if_pos ⟨hl, hm⟩]
  · rw [hx m hm]; ring

/-- **Every PSD occupied set has a dominant vector with entries `≤ 6`.** -/
theorem psd_dom {G : Mat n} {A : Finset (Fin n)} (hsym : ∀ a b, G a b = G b a) (hdiag : ∀ l ∈ A, G l l = 2)
    (hob : Obt G A) (hpsd : UGStrategy.PSDon G A) : ∃ D, Dom G A D ∧ ∀ l, D l ≤ 6 := by
  have hG := gcm_gcmOn hsym hdiag hob
  obtain ⟨D, h1, h0, hg, h6⟩ := psd_dom_gen hG A (fun x hx => by rw [Q_gcmOn G A hx]; exact hpsd x hx)
  exact ⟨D, ⟨h1, h0, fun l hl => by rw [← gv_gcmOn G A h0 hl]; exact hg l hl⟩, h6⟩

/-- **Corollary 2.5.** If the growth loop reports `indef`, the occupied set is not positive semidefinite. -/
theorem growLoop_indef_psd {G : Mat n} {A : Finset (Fin n)} (hsym : ∀ a b, G a b = G b a)
    (hdiag : ∀ l, G l l = 2) (hob : Obt G A) {k : ℕ} {b : Vec n} (hB : Below G A b)
    (hb0 : ∀ m, m ∉ A → b m = 0) (h : growLoop G A k b = .indef) : ¬ UGStrategy.PSDon G A := fun hpsd =>
  (growLoop_below hob hdiag k b hB hb0).2 h (psd_dom hsym (fun l _ => hdiag l) hob hpsd)

/-- A stabilized growth vector has `G b ≥ 0` on the occupied set. -/
lemma growLoop_stab {G : Mat n} {A : Finset (Fin n)} :
    ∀ (k : ℕ) (b b' : Vec n), growLoop G A k b = .ok b' → ∀ l ∈ A, 0 ≤ gb G b' l
  | 0, _, _, h => by simp [growLoop] at h
  | k + 1, b, b', h => by
    unfold growLoop at h
    split at h
    · rename_i hf
      simp only [GO.ok.injEq] at h; subst h
      intro l hl
      have := List.find?_eq_none.1 hf l (List.mem_finRange l)
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at this
      exact this hl
    · split_ifs at h
      exact growLoop_stab k _ b' h

/-! ### Components -/

lemma comp_eq_comp {G : Mat n} {A : Finset (Fin n)} (hsym : ∀ a b, G a b = G b a) {j : Fin n} (hj : j ∈ A) :
    comp G A j = SimpleDesc.comp G A j := by
  classical
  ext l
  constructor
  · intro hl
    have hp := mem_comp_path G A hsym hl
    have hlA := comp_subset G A hj hl
    simp only [SimpleDesc.comp, mem_filter]
    refine ⟨hlA, ?_⟩
    show Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ G a b ≠ 0) j l
    exact Relation.ReflTransGen.lift (fun x : comp G A j => (x : Fin n))
      (fun a b hab => ⟨comp_subset G A hj a.2, comp_subset G A hj b.2, hab⟩) hp
  · intro hl
    simp only [SimpleDesc.comp, mem_filter] at hl
    obtain ⟨-, hr⟩ := hl
    induction hr with
    | refl => exact self_mem_comp G A j
    | tail _ hab ih =>
      obtain ⟨-, hb, hne⟩ := hab
      exact comp_closed G A ih hb (by rwa [hsym])

lemma comp_cutConn' {G : Mat n} {A : Finset (Fin n)} (hsym : ∀ a b, G a b = G b a) {j : Fin n} (hj : j ∈ A) :
    CutConn G (comp G A j) := by
  rw [comp_eq_comp hsym hj]; exact SimpleDesc.comp_cutConn hsym A j

/-- No edges leave a component inside `A`. -/
lemma comp_sep {G : Mat n} {A : Finset (Fin n)} {j l m : Fin n} (hl : l ∈ comp G A j) (hm : m ∈ A)
    (hmC : m ∉ comp G A j) : G m l = 0 := by
  by_contra hne; exact hmC (comp_closed G A hl hm hne)

/-- **Lemma 2.3.** A component of a stabilized occupied set on which `G b` vanishes is an affine block whose
primitive null vector is the growth vector. -/
theorem affine_marks {G : Mat n} {A : Finset (Fin n)} (hsym : ∀ a b, G a b = G b a) (hdiag : ∀ l, G l l = 2)
    (hob : Obt G A) {b : Vec n} (hB : Below G A b) (hpos : ∀ l ∈ A, 1 ≤ b l) (hb0 : ∀ m, m ∉ A → b m = 0)
    (hstab : ∀ l ∈ A, 0 ≤ gb G b l) {j : Fin n} (hj : j ∈ A) (haff : ∀ l ∈ comp G A j, gb G b l = 0) :
    AffB (gcmOn G A) (comp G A j) (Ctx.marks (comp G A j) b) := by
  classical
  set C := comp G A j with hCdef
  set M := gcmOn G A
  have hM : GCM M := gcm_gcmOn hsym (fun l _ => hdiag l) hob
  have hCA : C ⊆ A := comp_subset G A hj
  have hconn : CutConn M C := by
    intro B hBC hB hBu
    obtain ⟨x, hx, y, hy, hxy⟩ := comp_cutConn' hsym hj B hBC hB hBu
    refine ⟨x, hx, y, hy, ?_⟩
    simp only [M, gcmOn, if_pos (And.intro (hCA (hBC hx)) (hCA (mem_sdiff.1 hy).1))]
    exact hxy
  have hmb0 : ∀ l, l ∉ C → Ctx.marks C b l = 0 := fun l hl => by simp [Ctx.marks, hl]
  have hmbA : ∀ l, l ∉ A → Ctx.marks C b l = 0 := fun l hl => hmb0 l (fun h => hl (hCA h))
  -- `G (Ctx.marks C b) = G b` on `C`
  have hgC : ∀ l ∈ C, gb G (Ctx.marks C b) l = gb G b l := fun l hl => by
    unfold gb
    refine sum_congr rfl fun m _ => ?_
    by_cases hm : m ∈ C
    · simp [Ctx.marks, hm]
    · rw [hmb0 m hm]
      by_cases hmA : m ∈ A
      · rw [hsym, comp_sep hl hmA hm]; ring
      · rw [hb0 m hmA]
  have hnull : ∀ l ∈ C, gv M (Ctx.marks C b) l = 0 := fun l hl => by
    rw [gv_gcmOn G A hmbA (hCA hl), hgC l hl, haff l hl]
  have hpsd : PSDJ M C := by
    have := UGPattern.psd_of_u (K := C) hM (Ctx.marks C b) (fun l hl => by
        have := hpos l (hCA hl); simp [Ctx.marks, hl]; omega)
      (fun l hl => by
        have := hnull l hl
        unfold gv at this
        rw [← sum_subset (subset_univ C) (fun m _ hm => by rw [hmb0 m hm, mul_zero])] at this
        rw [this])
    exact fun x hx => this x hx
  have hnpd : ¬ PDon M C := by
    intro hpd
    have hne : Ctx.marks C b ≠ 0 := fun h => by
      have h1 := congrFun h j
      have h2 := hpos j hj
      have hjC0 : j ∈ C := self_mem_comp G A j
      simp only [Ctx.marks, Pi.zero_apply] at h1
      rw [if_pos hjC0] at h1
      omega
    have := hpd _ hmb0 hne
    rw [Q_eq_sum_gv hM] at this
    have : ∑ l, Ctx.marks C b l * gv M (Ctx.marks C b) l = 0 := sum_eq_zero fun l _ => by
      by_cases hl : l ∈ C
      · rw [hnull l hl, mul_zero]
      · rw [hmb0 l hl, zero_mul]
    omega
  obtain ⟨d, hd⟩ := exists_affB hM hconn hpsd hnpd
  obtain ⟨m, hm⟩ := hd.gen _ hmb0 hnull
  have hjC : j ∈ C := self_mem_comp G A j
  -- the dominant vector `d` on `C`, `b` elsewhere
  set D : Vec n := fun l => if l ∈ C then d l else b l
  have hdom : Dom G A D := by
    refine ⟨fun l hl => ?_, fun l hl => ?_, fun l hl => ?_⟩
    · by_cases hlC : l ∈ C
      · simp only [D, if_pos hlC]; have := hd.pos l hlC; omega
      · simp only [D, if_neg hlC]; exact hpos l hl
    · simp only [D, if_neg (fun h => hl (hCA h))]; exact hb0 l hl
    · by_cases hlC : l ∈ C
      · have : gb G D l = gv M d l := by
          unfold gb gv; refine sum_congr rfl fun m _ => ?_
          by_cases hmC : m ∈ C
          · simp only [D, if_pos hmC, M, gcmOn, if_pos (And.intro hl (hCA hmC))]
          · simp only [D, if_neg hmC]
            rw [hd.supp m hmC]
            by_cases hmA : m ∈ A
            · rw [hsym, comp_sep hlC hmA hmC]; ring
            · rw [hb0 m hmA]; ring
        rw [this, hd.null l hlC]
      · have : gb G D l = gb G b l := by
          unfold gb; refine sum_congr rfl fun m _ => ?_
          by_cases hmC : m ∈ C
          · simp only [D, if_pos hmC]; rw [comp_sep hmC hl hlC]; ring
          · simp [D, hmC]
        rw [this]; exact hstab l hl
  have hbD := hB D hdom
  have hm1 : m = 1 := by
    have h1 := congrFun hm j
    have h2 := hbD j
    have h3 := hd.pos j hjC
    have h4 := hpos j hj
    simp only [Ctx.marks, if_pos hjC, Pi.smul_apply, smul_eq_mul, D] at h1 h2
    have hmpos : 0 < m := by
      by_contra hle; push Not at hle; nlinarith
    have : m * d j ≤ d j := by rw [← h1]; exact h2
    nlinarith
  rw [hm, hm1, one_smul]
  exact hd

end QuiverMutation.SimpleDesc.Phase
