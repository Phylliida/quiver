import Mathlib

open Turing ToPartrec

namespace TPLibScratch4
open Code

def csize : Code → ℕ
  | .zero' | .succ | .tail => 1
  | .cons f g | .comp f g | .case f g => csize f + csize g + 1
  | .fix f => csize f + 1

theorem fix_eval_stop {f : Code} {v w : List ℕ} (h : f.eval v = pure (0 :: w)) :
    f.fix.eval v = pure w := by
  rw [fix_eval]
  apply Part.eq_some_iff.2
  apply PFun.fix_stop
  rw [h]
  simp

theorem fix_eval_cont {f : Code} {v w : List ℕ} {n : ℕ} (h : f.eval v = pure ((n + 1) :: w)) :
    f.fix.eval v = f.fix.eval w := by
  rw [fix_eval]
  apply PFun.fix_fwd_eq
  rw [h]
  simp

/-! ### Mathlib's `prec` -/

/-- The loop body inside Mathlib's `Code.prec`. -/
def precG (g : Code) : Code :=
  cons tail <| cons succ <| cons (comp pred tail) <|
    cons (comp g <| cons Code.id <| comp tail tail) <| comp tail <| comp tail tail

theorem prec_eq (f g : Code) :
    prec f g = cons (comp (case Code.id (comp (comp (comp tail tail) (fix (precG g))) zero'))
      (cons head (cons (comp f tail) tail))) nil := rfl

theorem prec_eval {f g : Code} {v : List ℕ} {x : ℕ} {G : ℕ → ℕ → ℕ}
    (hf : f.eval v = pure [x]) (hg : ∀ k y, g.eval (k :: y :: v) = pure [G k y]) (n : ℕ) :
    (prec f g).eval (n :: v) = pure [Nat.rec (motive := fun _ => ℕ) x G n] := by
  set R : ℕ → ℕ := fun a => Nat.rec (motive := fun _ => ℕ) x G a with hR
  have hG : ∀ a b, (precG g).eval (a :: b :: R a :: v) = pure (b :: (a + 1) :: b.pred :: R (a + 1) :: v) := by
    intro a b
    simp [precG, hg, hR]
  have loop : ∀ b a, (fix (precG g)).eval (a :: b :: R a :: v) =
      pure ((a + b + 1) :: 0 :: R (a + b + 1) :: v) := by
    intro b
    induction b with
    | zero => intro a; exact fix_eval_stop (by simpa using hG a 0)
    | succ b ih =>
      intro a
      rw [fix_eval_cont (hG a (b + 1)), Nat.pred_eq_sub_one, Nat.add_sub_cancel, ih (a + 1),
        show a + 1 + b + 1 = a + (b + 1) + 1 by omega]
  cases n with
  | zero => simp [prec_eq, hf]
  | succ n =>
    have h0 : (fix (precG g)).eval (0 :: n :: x :: v) =
        pure ((n + 1) :: 0 :: G n (R n) :: v) := by
      simpa using loop n 0
    simp [prec_eq, hf, h0, -fix_eval, hR]

/-! ### Mathlib's `rfind` -/

/-- The loop body inside Mathlib's `Code.rfind`. -/
def rfindB (f : Code) : Code := cons f (cons succ tail)

theorem rfind_eq (f : Code) : rfind f = comp pred (comp (fix (rfindB f)) zero') := rfl

theorem rfind_eval_of {f : Code} {v : List ℕ} {F : ℕ → ℕ} (hf : ∀ n, f.eval (n :: v) = pure [F n])
    {k : ℕ} (hk : F k = 0) (hlt : ∀ m < k, F m ≠ 0) : (rfind f).eval v = pure [k] := by
  have hB : ∀ n, (rfindB f).eval (n :: v) = pure (F n :: (n + 1) :: v) := by
    intro n; simp [rfindB, hf]
  have loop : ∀ j, j ≤ k → (fix (rfindB f)).eval ((k - j) :: v) = pure ((k + 1) :: v) := by
    intro j
    induction j with
    | zero => intro _; rw [Nat.sub_zero]; exact fix_eval_stop (by rw [hB, hk])
    | succ j ih =>
      intro hj
      obtain ⟨c, hc⟩ : ∃ c, F (k - (j + 1)) = c + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_ne_zero (hlt _ (by omega))).symm⟩
      rw [fix_eval_cont (by rw [hB, hc]), show k - (j + 1) + 1 = k - j by omega]
      exact ih (by omega)
  have h := loop k le_rfl
  rw [Nat.sub_self] at h
  simp [rfind_eq, h, -fix_eval]

theorem rfind_eval {f : Code} {v : List ℕ} {F : ℕ → ℕ} (hf : ∀ n, f.eval (n :: v) = pure [F n]) :
    (rfind f).eval v = (fun n => [n]) <$> Nat.rfind (fun n => Part.some (decide (F n = 0))) := by
  have hB : ∀ n, (rfindB f).eval (n :: v) = pure (F n :: (n + 1) :: v) := by
    intro n; simp [rfindB, hf]
  ext x
  constructor
  · intro hx
    simp only [rfind_eq, comp_eval, zero'_eval, pure_bind] at hx
    obtain ⟨w, hw, hx⟩ := Part.mem_bind_iff.1 hx
    rw [fix_eval] at hw
    suffices H : ∀ l, w ∈ PFun.fix (fun v => Part.map (fun v => if v.headI = 0 then Sum.inl v.tail
        else Sum.inr v.tail) ((rfindB f).eval v)) l → ∀ m, l = m :: v → (∀ j < m, F j ≠ 0) →
        ∃ n, F n = 0 ∧ (∀ j < n, F j ≠ 0) ∧ w = (n + 1) :: v by
      obtain ⟨n, hn, hlt, rfl⟩ := H _ hw 0 rfl (by intro j hj; omega)
      rw [pred_eval] at hx
      simp only [List.headI_cons, Nat.pred_succ] at hx
      have hx' : x = [n] := Part.mem_some_iff.1 hx
      subst hx'
      exact Part.mem_map _ (Nat.mem_rfind.2 ⟨by simp [hn], fun {m} hm => by simp [hlt m hm]⟩)
    intro l hl
    refine PFun.fixInduction hl (fun l hl ih => ?_)
    rintro m rfl hm
    rw [PFun.mem_fix_iff, hB] at hl
    by_cases h : F m = 0
    · refine ⟨m, h, hm, ?_⟩
      simpa [h] using hl
    · refine ih ((m + 1) :: v) ?_ (m + 1) rfl ?_
      · rw [hB]; simp [h]
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        exacts [hm j hj, h]
  · intro hx
    obtain ⟨n, hn, rfl⟩ := Part.mem_map_iff _ |>.1 hx
    obtain ⟨h1, h2⟩ := Nat.mem_rfind.1 hn
    rw [rfind_eval_of hf (k := n) (by simpa using h1) (fun m hm => by simpa using h2 hm)]
    exact Part.mem_some _

/-! ### `fix` as a state machine -/

theorem fix_eval_machine {σ : Type*} {body : Code} (enc : σ → List ℕ) (out : σ → List ℕ)
    (step : σ → Option σ)
    (h_halt : ∀ s, step s = none → body.eval (enc s) = pure (0 :: out s))
    (h_step : ∀ s s', step s = some s' → ∃ n, body.eval (enc s) = pure ((n + 1) :: enc s'))
    (s : σ) : (fix body).eval (enc s) = (StateTransition.eval step s).map out := by
  ext x
  constructor
  · intro hx
    rw [fix_eval] at hx
    suffices H : ∀ l, x ∈ PFun.fix (fun v => Part.map (fun v => if v.headI = 0 then Sum.inl v.tail
        else Sum.inr v.tail) (body.eval v)) l → ∀ s, l = enc s →
        ∃ t ∈ StateTransition.eval step s, out t = x by
      obtain ⟨t, ht, rfl⟩ := H _ hx s rfl
      exact Part.mem_map out ht
    intro l hl
    refine PFun.fixInduction hl (fun l hl ih => ?_)
    rintro s rfl
    cases hs : step s with
    | none =>
      refine ⟨s, StateTransition.mem_eval.2 ⟨Relation.ReflTransGen.refl, hs⟩, ?_⟩
      rw [PFun.mem_fix_iff, h_halt s hs] at hl
      simp at hl
      exact hl.symm
    | some s' =>
      obtain ⟨n, hn⟩ := h_step s s' hs
      obtain ⟨t, ht, hx⟩ := ih (enc s') (by rw [hn]; simp) s' rfl
      refine ⟨t, ?_, hx⟩
      rwa [StateTransition.reaches_eval (Relation.ReflTransGen.single (show s' ∈ step s from hs))]
  · intro hx
    obtain ⟨t, ht, rfl⟩ := Part.mem_map_iff _ |>.1 hx
    obtain ⟨hr, hnone⟩ := StateTransition.mem_eval.1 ht
    clear hx ht
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => rw [fix_eval_stop (h_halt t hnone)]; exact Part.mem_some _
    | head hab _ ih =>
      obtain ⟨n, hn⟩ := h_step _ _ hab
      rw [fix_eval_cont hn]
      exact ih

end TPLibScratch4
