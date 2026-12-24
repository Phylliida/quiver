import QuiverMutation.SimpleDesc.EvictTotal

/-!
# Lemma 2.3 for any replay order (`LEVICT-PROOF.md` §2, Lemma 2.3)

"Step 5 on a PD component may be implemented by bulk evaluation with one replay without changing the run" — for a
replay in **any** order (any `Rep`, e.g. the worklist replay `pdRepW`): on a connected positive definite component
with positive heights, `pdEvR r c C k W = r.f n c C k W` whenever the fuel exceeds the root count. If the bulk
endpoint `W*` passes the height check, every checked positive play in any order passes all its checks and ends
exactly at `W*` (every prefix of a positive play stays below the sorted total, Lemmas 2.1–2.2); otherwise the replay
*is* the rule.

* `pd_post_letter`: removing a positive first firing from a sorted total (abstract, Lemma 2.1).
* `rp_of_corrLoop`: a checked positive play (any order) from a point below the bulk endpoint ends at it.
* `pdEvR_eq`: **Lemma 2.3, any replay** (generalizes `pdEv_eq_pdSort`).
-/

namespace QuiverMutation.SimpleDesc.Evict

open Finset UGFinite Affine Phase

section Abstract

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℤ}

/-- **Removing a positive first letter** from a sorted total of a connected PD block. -/
lemma pd_post_letter (hG : GCM G) (hpd : PosDefZ G) (hconn : CutConn G univ) {q R : ι → ℤ} (h : EndTot G q R)
    {i : ι} (hi : 0 < q i) : EndTot G (fireG G q i) (R - Pi.single i (q i)) := by
  obtain ⟨w, hw, rfl⟩ := h
  obtain ⟨w₁, hw₁⟩ := pd_sort_exists hG hpd _ (fireG G q i) rfl
  have hs : Sorted G q (i :: w₁) := ⟨⟨hi, hw₁.1⟩, hw₁.2⟩
  have e := (pd_sort_unique hG hpd hconn hw hs).1
  refine ⟨w₁, hw₁, ?_⟩
  rw [e]
  simp [regG]

/-- A nonpositive functional has sorted total `0`. -/
lemma pd_endTot_zero (hG : GCM G) (hpd : PosDefZ G) (hconn : CutConn G univ) {q R : ι → ℤ} (h : EndTot G q R)
    (hq : ∀ a, q a ≤ 0) : R = 0 := by
  obtain ⟨w, hw, rfl⟩ := h
  have h0 : Sorted G q [] := ⟨trivial, hq⟩
  rw [(pd_sort_unique hG hpd hconn hw h0).1]
  rfl

end Abstract

variable {n : ℕ} {c : Ctx n}

/-- **A checked positive play in any order from below the bulk endpoint** `W*` (a point from which `W* − W` is a
sorted total): if `W*` passes the height check, the play never fails a check and continues exactly at `W*`. -/
theorem rp_of_corrLoop (hh : ∀ l, 0 < c.h l) {C : Finset (Fin n)} (hgcm : GCM (GJ c C)) (hpd : PosDefZ (GJ c C))
    (hconn : CutConn c.G C) {Ws : Vec n} (hc : hcheck c.H (c.ht Ws) = .cont) {W : Vec n} {o : PO n}
    (h : RP c C W o) : EndTot (GJ c C) (qW c C W) (fun a => Ws a - W a) → (∀ l, l ∉ C → Ws l = W l) →
      o ≠ .oof → o = .cont Ws := by
  have hconn' := cutConn_GJ c hconn
  -- after a positive firing at `l ∈ C` the invariant persists and the new point lies below `Ws`
  have key : ∀ (W : Vec n) (l : Fin n) (hl : l ∈ C), 0 < c.p W l →
      EndTot (GJ c C) (qW c C W) (fun a => Ws a - W a) → (∀ m, m ∉ C → Ws m = W m) →
      EndTot (GJ c C) (qW c C (c.fire W l)) (fun a => Ws a - c.fire W l a) ∧
        (∀ m, m ∉ C → Ws m = c.fire W l m) ∧ ∀ m, c.fire W l m ≤ Ws m := by
    intro W l hl hp hE hoff
    have h1 := pd_post_letter hgcm hpd hconn' hE (i := ⟨l, hl⟩) hp
    rw [← qW_fire c C W hl c.gsym] at h1
    have e : ((fun a : C => Ws a - W a) - Pi.single ⟨l, hl⟩ (qW c C W ⟨l, hl⟩)) =
        fun a : C => Ws a - c.fire W l a := by
      funext a
      by_cases ha : a = ⟨l, hl⟩
      · subst ha; simp [qW, Ctx.fire, ev]; ring
      · have : (a : Fin n) ≠ l := fun e => ha (Subtype.ext e)
        simp [ha, Ctx.fire, ev, this]
    rw [e] at h1
    have hoff' : ∀ m, m ∉ C → Ws m = c.fire W l m := fun m hm => by
      have : m ≠ l := fun e => hm (e ▸ hl)
      rw [hoff m hm]; simp [Ctx.fire, ev, this]
    refine ⟨h1, hoff', fun m => ?_⟩
    by_cases hm : m ∈ C
    · have := h1.nonneg ⟨m, hm⟩; simp only at this; omega
    · rw [hoff' m hm]
  induction h with
  | @done W hs =>
    intro hE hoff _
    have hq : ∀ a, qW c C W a ≤ 0 := fun a => hs (fun l hl => hgcm.diag ⟨l, hl⟩) a a.2
    have h0 := pd_endTot_zero hgcm hpd hconn' hE hq
    congr 1
    funext m
    by_cases hm : m ∈ C
    · have := congrFun h0 ⟨m, hm⟩; simp only [Pi.zero_apply] at this; omega
    · exact (hoff m hm).symm
  | @step W l o hl hp _ _ ih =>
    intro hE hoff ho
    obtain ⟨h1, h2, -⟩ := key W l hl hp hE hoff
    exact ih h1 h2 ho
  | @halt W l hl hp hnc =>
    intro hE hoff _
    obtain ⟨-, -, hle⟩ := key W l hl hp hE hoff
    have hht : c.ht Ws ≤ c.ht (c.fire W l) := by
      unfold Ctx.ht
      have : c.h ⬝ᵥ c.fire W l ≤ c.h ⬝ᵥ Ws :=
        Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hle m) (hh m).le
      linarith
    have hchk : c.chk (c.fire W l) = .cont (c.fire W l) := by
      unfold Ctx.chk; rw [hcheck_cont_mono hc hht]
    exact absurd hchk (hnc _)
  | oof => intro _ _ ho; exact absurd rfl ho

/-- **Lemma 2.3 for any replay order.** On a connected positive definite component with positive heights and fuel
above the root count, bulk evaluation with one replay (`pdEvR r`) equals the rule's own checked positive play in the
replay's order (`r.f`): if the bulk endpoint passes the check, so does every intermediate point of every positive
play, and the play ends at the same endpoint; otherwise the replay is the rule. -/
theorem pdEvR_eq (r : Rep) (hh : ∀ l, 0 < c.h l) {C : Finset (Fin n)} (hgcm : GCM (GJ c C))
    (hpd : PosDefZ (GJ c C)) (hconn : CutConn c.G C) {k : ℕ} {W : Vec n}
    (hk : UGFinite.N hgcm hpd (qW c C W) < k) : pdEvR r c C k W = r.f n c C k W := by
  unfold pdEvR
  rcases hcl : c.corrLoop C k W with _ | Ws
  · exact absurd hcl (corrLoop_pd hgcm hpd k W hk)
  · simp only
    split
    · rename_i hc
      obtain ⟨hE, hoff⟩ := corr_sort c C c.gsym k W Ws hcl
      exact (rp_of_corrLoop hh hgcm hpd hconn hc (r.ok.play c C k W) hE hoff
        (r.ok.fuel c C k W (playLt_of_N hgcm hpd hk))).symm
    · rfl

end QuiverMutation.SimpleDesc.Evict
