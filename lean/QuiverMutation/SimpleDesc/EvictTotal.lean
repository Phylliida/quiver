import QuiverMutation.SimpleDesc.EvictOps
import QuiverMutation.SimpleDesc.EvictSort

/-!
# LEVICT: the PD step fires the sorted total (`LEVICT-PROOF.md` end of §2)

* `pdSort_sort`, `pdEv_sort`: when the PD step of LEVICT continues the call, its change `W' − W` is supported on
  the component and is the fired total of a sort of the pairings `p_J` (`EndTot`), like `Phase.corr_sort`.
* `pdEv_sortedTotal`: on a connected PD component this is **the** sorted total `R*(p_J)`: the fired total of every
  sort (Lemma 2.1, `pd_sort_unique`).
-/

namespace QuiverMutation.SimpleDesc.Evict

open Finset UGFinite Affine Phase

variable {n : ℕ}

/-- A connected set gives a connected Gram matrix on the subtype. -/
lemma cutConn_GJ (c : Ctx n) {C : Finset (Fin n)} (hC : CutConn c.G C) : CutConn (GJ c C) univ := by
  intro B _ hB hBu
  obtain ⟨a, ha⟩ : ∃ a, a ∉ B := by
    by_contra h; push Not at h; exact hBu (eq_univ_of_forall h)
  have hB'C : B.map (Function.Embedding.subtype _) ⊆ C := fun x hx => by
    obtain ⟨a, -, rfl⟩ := mem_map.1 hx; exact a.2
  have hB'u : B.map (Function.Embedding.subtype _) ≠ C := fun h => by
    have : (a : Fin n) ∈ B.map (Function.Embedding.subtype _) := by rw [h]; exact a.2
    obtain ⟨a', ha', he⟩ := mem_map.1 this
    exact ha (by rwa [← Subtype.ext he])
  obtain ⟨j, hj, l, hl, hjl⟩ := hC _ hB'C (hB.map) hB'u
  obtain ⟨j', hj', rfl⟩ := mem_map.1 hj
  rw [mem_sdiff] at hl
  refine ⟨j', hj', ⟨l, hl.1⟩, ?_, hjl⟩
  simp only [mem_sdiff, mem_univ, true_and]
  exact fun h => hl.2 (mem_map.2 ⟨_, h, rfl⟩)

/-- A checked positive play that continues is a sort. -/
lemma pdSort_sort (c : Ctx n) (C : Finset (Fin n)) (hsym : ∀ a b, c.G a b = c.G b a) :
    ∀ (k : ℕ) (W W' : Vec n), c.pdSort C k W = .cont W' →
      EndTot (GJ c C) (qW c C W) (fun a => W' a - W a) ∧ ∀ l, l ∉ C → W' l = W l
  | 0, _, _, h => by simp [Ctx.pdSort] at h
  | k + 1, W, W', h => by
    unfold Ctx.pdSort at h
    split at h
    · rename_i hnone
      simp only [PO.cont.injEq] at h; subst h
      refine ⟨⟨[], ⟨trivial, fun a => ?_⟩, by funext a; simp [regG]⟩, fun _ _ => rfl⟩
      have := List.find?_eq_none.1 hnone a (List.mem_finRange _)
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at this
      exact this a.2
    · rename_i l hl
      have hl' := List.find?_some hl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hl'
      obtain ⟨hlC, hpos⟩ := hl'
      obtain ⟨W₁, h1, h2⟩ := PO.bind_cont h
      have e := chk_cont_eq h1; subst e
      obtain ⟨⟨w, hw, hR⟩, hoff⟩ := pdSort_sort c C hsym k _ W' h2
      rw [qW_fire c C W hlC hsym] at hw hR
      refine ⟨⟨⟨l, hlC⟩ :: w, ⟨⟨hpos, hw.1⟩, hw.2⟩, ?_⟩, fun m hm => ?_⟩
      · funext a
        simp only [regG, Pi.add_apply, hR, Ctx.fire, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases ha : a = ⟨l, hlC⟩
        · subst ha; simp [qW, ev]; ring
        · have : (a : Fin n) ≠ l := fun e => ha (Subtype.ext e)
          simp [ha, ev, this]
      · rw [hoff m hm]
        have : m ≠ l := fun e => hm (e ▸ hlC)
        simp [Ctx.fire, ev, this]

/-- A checked positive play in any order (`RP`) that continues is a sort (generalizes `pdSort_sort`). -/
lemma rp_sort (c : Ctx n) (C : Finset (Fin n)) (hsym : ∀ a b, c.G a b = c.G b a) (hd : ∀ l ∈ C, c.G l l = 2)
    {W W' : Vec n} {o : PO n} (h : RP c C W o) (ho : o = .cont W') :
    EndTot (GJ c C) (qW c C W) (fun a => W' a - W a) ∧ ∀ l, l ∉ C → W' l = W l := by
  induction h with
  | done hs =>
    obtain rfl := PO.cont.inj ho
    refine ⟨⟨[], ⟨trivial, fun a => ?_⟩, by funext a; simp [regG]⟩, fun _ _ => rfl⟩
    exact hs hd a a.2
  | @step W l o hlC hpos _ _ ih =>
    obtain ⟨⟨w, hw, hR⟩, hoff⟩ := ih ho
    rw [qW_fire c C W hlC hsym] at hw hR
    refine ⟨⟨⟨l, hlC⟩ :: w, ⟨⟨hpos, hw.1⟩, hw.2⟩, ?_⟩, fun m hm => ?_⟩
    · funext a
      simp only [regG, Pi.add_apply, hR, Ctx.fire, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases ha : a = ⟨l, hlC⟩
      · subst ha; simp [qW, ev]; ring
      · have : (a : Fin n) ≠ l := fun e => ha (Subtype.ext e)
        simp [ha, ev, this]
    · rw [hoff m hm]
      have : m ≠ l := fun e => hm (e ▸ hlC)
      simp [Ctx.fire, ev, this]
  | @halt W l _ _ hnc => exact absurd ho (hnc W')
  | oof => simp at ho

/-- **The PD step fires a sorted total, any replay**: when `pdEvR r` continues, `W' − W` is supported on `C` and
is the fired total of a sort of `p_C`. -/
lemma pdEvR_sort (r : Rep) (c : Ctx n) (C : Finset (Fin n)) (hsym : ∀ a b, c.G a b = c.G b a)
    (hd : ∀ l ∈ C, c.G l l = 2) {k : ℕ} {W W' : Vec n} (h : pdEvR r c C k W = .cont W') :
    EndTot (GJ c C) (qW c C W) (fun a => W' a - W a) ∧ ∀ l, l ∉ C → W' l = W l := by
  unfold pdEvR at h
  rcases hcl : c.corrLoop C k W with _ | W₁ <;> rw [hcl] at h
  · simp at h
  · simp only at h
    split at h
    · simp only [PO.cont.injEq] at h; subst h; exact corr_sort c C hsym k W W₁ hcl
    · exact rp_sort c C hsym hd (r.ok.play c C k W) h

/-- **The PD step fires the sorted total `R*(p_J)`, any replay** (`LEVICT-PROOF.md` §2, Lemmas 2.1, 2.3): on a
connected positive definite component, the change of a continuing PD step is the fired total of *every* sort. -/
theorem pdEvR_sortedTotal (r : Rep) (c : Ctx n) {C : Finset (Fin n)} (hsym : ∀ a b, c.G a b = c.G b a)
    (hgcm : GCM (GJ c C)) (hpd : PosDefZ (GJ c C)) (hconn : CutConn c.G C) {k : ℕ} {W W' : Vec n}
    (h : pdEvR r c C k W = .cont W') {w : List C} (hw : Sorted (GJ c C) (qW c C W) w) :
    regG (GJ c C) (qW c C W) w = (fun a : C => W' a - W a) ∧ ∀ l, l ∉ C → W' l = W l := by
  obtain ⟨⟨v, hv, hvR⟩, hoff⟩ := pdEvR_sort r c C hsym (fun l hl => hgcm.diag ⟨l, hl⟩) h
  refine ⟨?_, hoff⟩
  rw [← hvR]
  exact (pd_sort_unique hgcm hpd (cutConn_GJ c hconn) hw hv).1

/-- **The PD step fires a sorted total**: when `pdEv` continues, `W' − W` is supported on `C` and is the fired
total of a sort of `p_C`. -/
lemma pdEv_sort (c : Ctx n) (C : Finset (Fin n)) (hsym : ∀ a b, c.G a b = c.G b a) {k : ℕ} {W W' : Vec n}
    (h : pdEv c C k W = .cont W') :
    EndTot (GJ c C) (qW c C W) (fun a => W' a - W a) ∧ ∀ l, l ∉ C → W' l = W l := by
  unfold pdEv at h
  rcases hcl : c.corrLoop C k W with _ | W₁ <;> rw [hcl] at h
  · simp at h
  · simp only at h
    split at h
    · simp only [PO.cont.injEq] at h; subst h; exact corr_sort c C hsym k W W₁ hcl
    · exact pdSort_sort c C hsym k W W' h

/-- **The PD step fires the sorted total `R*(p_J)`** (`LEVICT-PROOF.md` §2, Lemmas 2.1, 2.3): on a connected
positive definite component, the change of a continuing PD step is the fired total of *every* sort of `p_J`. -/
theorem pdEv_sortedTotal (c : Ctx n) {C : Finset (Fin n)} (hsym : ∀ a b, c.G a b = c.G b a)
    (hgcm : GCM (GJ c C)) (hpd : PosDefZ (GJ c C)) (hconn : CutConn c.G C) {k : ℕ} {W W' : Vec n}
    (h : pdEv c C k W = .cont W') {w : List C} (hw : Sorted (GJ c C) (qW c C W) w) :
    regG (GJ c C) (qW c C W) w = (fun a : C => W' a - W a) ∧ ∀ l, l ∉ C → W' l = W l := by
  obtain ⟨⟨v, hv, hvR⟩, hoff⟩ := pdEv_sort c C hsym h
  refine ⟨?_, hoff⟩
  rw [← hvR]
  exact (pd_sort_unique hgcm hpd (cutConn_GJ c hconn) hw hv).1

end QuiverMutation.SimpleDesc.Evict
