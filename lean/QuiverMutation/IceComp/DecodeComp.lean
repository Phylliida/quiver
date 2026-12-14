import QuiverMutation.IceComp.Decode

/-!
# `InW ≤_T N`-membership (`ICEC-PROOF.md` §7 + Lemma 8.4 (d))

`candW` is primitive recursive; with `inW_iff` and `turing_of_or`: **`inw_le_nmem`**.
-/

namespace IceComp

open QuiverMutation Tang Matrix

variable {α : Type*} [Primcodable α]

lemma primrec_eDiv (c : ℕ) {f : α → ℤ} (hf : Primrec f) : Primrec fun a => eDiv (f a) c :=
  (Primrec.ite ((Primrec.primrecPred primrec_nonneg).comp hf)
    (primrec_int_ofNat.comp (Primrec.nat_div.comp (primrec_int_toNat.comp hf) (Primrec.const c)))
    (primrec_int_neg.comp (primrec_int_ofNat.comp (Primrec.nat_div.comp (primrec_int_negPart.comp hf)
      (Primrec.const c))))).of_eq fun a => rfl

lemma primrec_abs {f : α → ℤ} (hf : Primrec f) : Primrec fun a => |f a| :=
  (primrec_int_ofNat.comp (primrec_natAbs.comp hf)).of_eq fun a => Int.natCast_natAbs _

lemma primrec_Zof4 {x0 x1 x2 x3 : α → ℤ} (h0 : Primrec x0) (h1 : Primrec x1) (h2 : Primrec x2)
    (h3 : Primrec x3) : Primrec fun a => (Zof4 (x0 a) (x1 a) (x2 a) (x3 a) : Mat 2) := by
  have hz : Primrec fun a => eDiv (x3 a - x0 a - 2 * (x2 a - x0 a) + (x1 a - x0 a)) 128 :=
    primrec_eDiv 128 (Primrec.int_add (Primrec.int_sub (Primrec.int_sub h3 h0)
      (Primrec.int_mul (Primrec.const 2) (Primrec.int_sub h2 h0))) (Primrec.int_sub h1 h0))
  have ht : Primrec fun a => eDiv (x2 a - x0 a - (x1 a - x0 a) -
      192 * eDiv (x3 a - x0 a - 2 * (x2 a - x0 a) + (x1 a - x0 a)) 128) 16 :=
    primrec_eDiv 16 (Primrec.int_sub (Primrec.int_sub (Primrec.int_sub h2 h0) (Primrec.int_sub h1 h0))
      (Primrec.int_mul (Primrec.const 192) hz))
  refine pr_of_ent fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact (primrec_eDiv 2 (Primrec.int_sub h0 ht)).of_eq fun a => rfl
  · exact (primrec_eDiv 4 (Primrec.int_sub (Primrec.int_add (Primrec.int_mul (Primrec.const 16) ht)
      (Primrec.int_mul (Primrec.const 64) hz)) (Primrec.int_sub h1 h0))).of_eq fun a => rfl
  · exact hz.of_eq fun a => rfl
  · exact (primrec_eDiv 2 (Primrec.int_add h0 ht)).of_eq fun a => rfl

lemma primrec_allW {γ : Type*} [Primcodable γ] (al : List γ) : Primrec (allW al) := by
  have hs : Primrec₂ fun (_ : ℕ) (L : List (List γ)) => wstep al L :=
    (Primrec.list_cons.comp (Primrec.const []) (Primrec.list_flatMap (Primrec.const al)
      (Primrec.list_map (Primrec.snd.comp Primrec.fst) (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst)
        Primrec.snd).to₂).to₂)).to₂
  exact (Primrec.nat_iterate Primrec.id (Primrec.const [[]]) hs).of_eq fun n => rfl

variable {k : ℕ} (R : List (WordProblem.Word k))

lemma primrec_ZofP : Primrec (ZofP R : (Fin (mP R) → ℤ) → Mat 2) :=
  primrec_Zof4 (Primrec.fin_app.comp Primrec.id (Primrec.const _))
    (Primrec.fin_app.comp Primrec.id (Primrec.const _)) (Primrec.fin_app.comp Primrec.id (Primrec.const _))
    (Primrec.fin_app.comp Primrec.id (Primrec.const _))

lemma primrec_evP2 : Primrec fun Z : Mat 2 => evP R (vec2 Z) := by
  refine primrec_finFun fun i => ?_
  have e : ∀ Z : Mat 2, evP R (vec2 Z) i = Z 0 0 * nv R i (1, 1) - Z 0 1 * nv R i (1, 0) -
      Z 1 0 * nv R i (0, 1) + Z 1 1 * nv R i (0, 0) := fun Z => rfl
  refine (Primrec.int_add (Primrec.int_sub (Primrec.int_sub
    (Primrec.int_mul (pr_ent Primrec.id 0 0) (Primrec.const _))
    (Primrec.int_mul (pr_ent Primrec.id 0 1) (Primrec.const _)))
    (Primrec.int_mul (pr_ent Primrec.id 1 0) (Primrec.const _)))
    (Primrec.int_mul (pr_ent Primrec.id 1 1) (Primrec.const _))).of_eq fun Z => (e Z).symm

lemma primrec_nZ : Primrec (nZ : Mat 2 → ℕ) :=
  primrec_int_toNat.comp (Primrec.int_add (Primrec.int_add (Primrec.int_add
    (primrec_abs (pr_ent Primrec.id 0 0)) (primrec_abs (pr_ent Primrec.id 0 1)))
    (primrec_abs (pr_ent Primrec.id 1 0))) (primrec_abs (pr_ent Primrec.id 1 1)))

lemma primrec_thW : Primrec (thW : LW k → LW k) :=
  Primrec.list_map Primrec.id
    (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.not.comp (Primrec.snd.comp Primrec.snd))).to₂

lemma primrec_candW : Primrec (candW R) := by
  have hZ := primrec_ZofP R
  have hW : Primrec fun x' : Fin (mP R) → ℤ => allW (alphA k) (nZ (ZofP R x')) :=
    (primrec_allW _).comp (primrec_nZ.comp hZ)
  have hin : Primrec₂ fun (p : (Fin (mP R) → ℤ) × LW k) (b : LW k) =>
      if wmatF p.2 * Xm * adj2 (wmatF b) = ZofP R p.1 then [p.2 ++ invA (thW b)] else [] :=
    (Primrec.ite (Primrec.eq.comp (pr_mul (pr_mul (primrec_wmatF.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.const Xm)) (pr_adj2 (primrec_wmatF.comp Primrec.snd))) (hZ.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.list_cons.comp (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst)
        (primrec_invA.comp (primrec_thW.comp Primrec.snd))) (Primrec.const []))
      (Primrec.const [])).to₂
  have hout : Primrec₂ fun (x' : Fin (mP R) → ℤ) (a : LW k) =>
      (allW (alphA k) (nZ (ZofP R x'))).flatMap fun b =>
        if wmatF a * Xm * adj2 (wmatF b) = ZofP R x' then [a ++ invA (thW b)] else [] :=
    (Primrec.list_flatMap (hW.comp Primrec.fst) hin).to₂
  exact (Primrec.ite (Primrec.eq.comp ((primrec_evP2 R).comp hZ) Primrec.id)
    (Primrec.list_flatMap hW hout) (Primrec.const [])).of_eq fun x' => rfl

/-- **Decoding reduction**: reachability of block data is Turing reducible to `N`-membership. -/
theorem inw_le_nmem :
    TuringReducible (CEFam.chiP (InWD R)) (CEFam.chiP fun w : LW k => FreeGroup.mk w ∈ NsubJ (TL R)) :=
  turing_of_or (primrec_candW R) (inW_iff R)

end IceComp
