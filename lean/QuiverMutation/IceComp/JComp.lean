import QuiverMutation.IceComp.JAlg
import QuiverMutation.IceComp.Main

/-!
# `WP(J) ≤_T WP(G)` (`ICEC-PROOF.md` Lemma 8.2)

The stack algorithm of `JAlg.lean` is primitive recursive apart from its oracle calls; with `turing_of_fold`:
**`kmem_le_wp`**: membership in `K = ⟨⟨R_J⟩⟩` (the word problem of `J`) is Turing reducible to `WP(P)`.
-/

namespace IceComp

open QuiverMutation Tang

section Prim

variable {α : Type*} [Primcodable α]

lemma primrec_natAbs : Primrec Int.natAbs :=
  (Primrec.nat_add.comp primrec_int_toNat primrec_int_negPart).of_eq fun z => by omega

lemma primrec_nonneg : Primrec fun m : ℤ => decide (0 ≤ m) :=
  (Primrec.eq.comp primrec_int_negPart (Primrec.const 0)).decide.of_eq fun m => by
    by_cases h : 0 ≤ m
    · simp only [h, decide_true, decide_eq_true_eq]; omega
    · simp only [h, decide_false, decide_eq_false_iff_not]; omega

lemma primrec_vsmul {n : ℕ} {f : α → ℤ} {v : α → Fin n → ℤ} (hf : Primrec f) (hv : Primrec v) :
    Primrec fun a => f a • v a :=
  primrec_finFun fun i => (Primrec.int_mul hf (Primrec.fin_app.comp hv (Primrec.const i))).of_eq fun a => by
    simp

lemma primrec_vadd {n : ℕ} {v w : α → Fin n → ℤ} (hv : Primrec v) (hw : Primrec w) :
    Primrec fun a => v a + w a :=
  primrec_finFun fun i => (Primrec.int_add (Primrec.fin_app.comp hv (Primrec.const i))
    (Primrec.fin_app.comp hw (Primrec.const i))).of_eq fun a => by simp

end Prim

variable {k : ℕ} {α : Type*} [Primcodable α]

lemma primrec_dom : Primrec (dom : DI k → Fin (k + 2)) := Primrec.dom_finite _

lemma primrec_eV : Primrec (eV : DI k → Fin (k + 2) → ℤ) := Primrec.dom_finite _

lemma primrec_powW : Primrec₂ (powW : DI k → ℤ → WordProblem.Word k) := by
  have hl : Primrec fun p : DI k × Bool => letW p.1 p.2 := Primrec.dom_finite _
  refine Primrec.list_flatMap (Primrec.list_range.comp (primrec_natAbs.comp Primrec.snd)) ?_
  exact (hl.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) (primrec_nonneg.comp
    (Primrec.snd.comp Primrec.fst)))).to₂

lemma primrec_crd {f : α → DI k} {r : α → Rep k} (hf : Primrec f) (hr : Primrec r) :
    Primrec fun a => (r a).2 (dom (f a)) :=
  Primrec.fin_app.comp (Primrec.snd.comp hr) (primrec_dom.comp hf)

lemma primrec_dRep {f : α → DI k} {m : α → ℤ} (hf : Primrec f) (hm : Primrec m) :
    Primrec fun a => dRep (f a) (m a) :=
  Primrec.pair (primrec_powW.comp hf hm) (primrec_vsmul hm (primrec_eV.comp hf))

lemma primrec_mulRep {r r' : α → Rep k} (hr : Primrec r) (hr' : Primrec r') :
    Primrec fun a => mulRep (r a) (r' a) :=
  Primrec.pair (Primrec.list_append.comp (Primrec.fst.comp hr) (Primrec.fst.comp hr'))
    (primrec_vadd (Primrec.snd.comp hr) (Primrec.snd.comp hr'))

lemma primrec_qW {f : α → DI k} {r : α → Rep k} (hf : Primrec f) (hr : Primrec r) :
    Primrec fun a => qW (f a) (r a) :=
  Primrec.list_append.comp (Primrec.fst.comp hr) (primrec_powW.comp hf
    (primrec_int_neg.comp (primrec_crd hf hr)))

lemma primrecPred_vok {f : α → DI k} {r : α → Rep k} (hf : Primrec f) (hr : Primrec r) :
    PrimrecPred fun a => vok (f a) (r a) :=
  Primrec.eq.comp (Primrec.snd.comp hr) (primrec_vsmul (primrec_crd hf hr) (primrec_eV.comp hf))

lemma primrec_sstep : Primrec fun t : DI k × JSt k × Bool => sstep t.1 t.2.1 t.2.2 := by
  have hd : Primrec fun t : DI k × JSt k × Bool => t.1 := Primrec.fst
  have hs : Primrec fun t : DI k × JSt k × Bool => t.2.1 := Primrec.fst.comp Primrec.snd
  have hans : Primrec fun t : DI k × JSt k × Bool => t.2.2 := Primrec.snd.comp Primrec.snd
  have hcur : Primrec fun t : DI k × JSt k × Bool => t.2.1.1 := Primrec.fst.comp hs
  have hst : Primrec fun t : DI k × JSt k × Bool => t.2.1.2.1 := Primrec.fst.comp (Primrec.snd.comp hs)
  have hbit : Primrec fun t : DI k × JSt k × Bool => t.2.1.2.2 := Primrec.snd.comp (Primrec.snd.comp hs)
  have hhead : Primrec fun t : DI k × JSt k × Bool => t.2.1.2.1.head?.map Prod.fst :=
    Primrec.option_map (Primrec.list_head?.comp hst) (Primrec.fst.comp Primrec.snd).to₂
  have hc : PrimrecPred fun t : DI k × JSt k × Bool =>
      t.2.1.2.1.head?.map Prod.fst = some t.1 ∧ vok t.1 t.2.1.1 ∧ t.2.2 = true :=
    PrimrecPred.and (Primrec.eq.comp hhead (Primrec.option_some.comp hd))
      (PrimrecPred.and (primrecPred_vok hd hcur) (Primrec.eq.comp hans (Primrec.const true)))
  have hg : Primrec fun t : DI k × JSt k × Bool =>
      (t.2.1.2.1.head?.getD (t.1, (([], 0) : Rep k))).2 :=
    Primrec.snd.comp (Primrec.option_getD.comp (Primrec.list_head?.comp hst)
      (Primrec.pair hd (Primrec.const (([], 0) : Rep k))))
  have h1 : Primrec fun t : DI k × JSt k × Bool =>
      ((mulRep (t.2.1.2.1.head?.getD (t.1, (([], 0) : Rep k))).2 (dRep t.1 (-(t.2.1.1.2 (dom t.1)))),
        t.2.1.2.1.tail, t.2.1.2.2) : JSt k) :=
    Primrec.pair (primrec_mulRep hg (primrec_dRep hd (primrec_int_neg.comp (primrec_crd hd hcur))))
      (Primrec.pair (Primrec.list_tail.comp hst) hbit)
  have h2 : Primrec fun t : DI k × JSt k × Bool =>
      (((([], 0) : Rep k)), (t.1, t.2.1.1) :: t.2.1.2.1, t.2.1.2.2) :=
    Primrec.pair (Primrec.const _) (Primrec.pair (Primrec.list_cons.comp (Primrec.pair hd hcur) hst) hbit)
  exact (Primrec.ite hc h1 h2).of_eq fun t => rfl

lemma primrec_jstep : Primrec fun t : JSt k × Option (Ltr k) × Bool => jstep t.1 t.2.1 t.2.2 := by
  have hs : Primrec fun t : JSt k × Option (Ltr k) × Bool => t.1 := Primrec.fst
  have hans : Primrec fun t : JSt k × Option (Ltr k) × Bool => t.2.2 := Primrec.snd.comp Primrec.snd
  have hq : Primrec fun p : (JSt k × Option (Ltr k) × Bool) × Ltr k => p.2 := Primrec.snd
  have hss : Primrec fun p : (JSt k × Option (Ltr k) × Bool) × Ltr k => sstep p.2.1 p.1.1 p.1.2.2 :=
    primrec_sstep.comp (Primrec.pair (Primrec.fst.comp hq) (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
  have hsome : Primrec₂ fun (t : JSt k × Option (Ltr k) × Bool) (q : Ltr k) =>
      (bif q.2 then ((mulRep (sstep q.1 t.1 t.2.2).1 (dRep q.1 1), (sstep q.1 t.1 t.2.2).2) : JSt k)
        else sstep q.1 t.1 t.2.2) :=
    (Primrec.cond (Primrec.snd.comp hq)
      (Primrec.pair (primrec_mulRep (Primrec.fst.comp hss) (primrec_dRep (Primrec.fst.comp hq)
        (Primrec.const 1))) (Primrec.snd.comp hss)) hss).to₂
  have hnone : Primrec fun t : JSt k × Option (Ltr k) × Bool => ((t.1.1, t.1.2.1, t.2.2) : JSt k) :=
    Primrec.pair (Primrec.fst.comp hs) (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp hs)) hans)
  refine (Primrec.option_casesOn (Primrec.fst.comp Primrec.snd) hnone hsome).of_eq fun t => ?_
  rcases t with ⟨s, _ | ⟨d, _ | _⟩, b⟩ <;> rfl

lemma primrec_jquery : Primrec fun t : JSt k × Option (Ltr k) => jquery t.1 t.2 := by
  have hsome : Primrec₂ fun (t : JSt k × Option (Ltr k)) (q : Ltr k) => qW q.1 t.1.1 :=
    (primrec_qW (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).to₂
  refine (Primrec.option_casesOn Primrec.snd (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) hsome).of_eq
    fun t => ?_
  rcases t with ⟨s, _ | q⟩ <;> rfl

lemma primrec_jls : Primrec (jls : LW k → List (Option (Ltr k))) :=
  Primrec.list_append.comp (Primrec.list_map Primrec.id
    (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd)).to₂) (Primrec.const [none])

lemma primrec_jacc : Primrec (jacc : JSt k → Bool) := by
  have h : PrimrecPred fun s : JSt k => s.2.1 = [] ∧ s.1.2 = 0 ∧ s.2.2 = true :=
    PrimrecPred.and (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const []))
      (PrimrecPred.and (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 0))
        (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const true)))
  exact h.decide

variable (R : List (WordProblem.Word k))

/-- **Lemma 8.2**: the word problem of `J` (membership in `K = ⟨⟨R_J⟩⟩`) is Turing reducible to `WP(P)`. -/
theorem kmem_le_wp :
    TuringReducible (CEFam.chiP fun w : LW k => FreeGroup.mk w ∈ KJ R)
      (CEFam.chiP (WordProblem.IsTrivial R)) := by
  classical
  refine turing_of_fold (Ot R) (fun q => by simp [Ot]) jls (fun _ => jinit) (fun _ s c => jquery s c)
    (fun _ s c ans => jstep s c ans) (fun _ s => Part.some (jacc s)) primrec_jls.to_comp
    (Computable.const _) (primrec_jquery.comp Primrec.snd).to_comp
    (primrec_jstep.comp Primrec.snd).to_comp
    (primrec_jacc.comp Primrec.snd).to_comp.to₂.partrec₂ fun w => ⟨_, Part.mem_some _, jalg_correct R w⟩

end IceComp
