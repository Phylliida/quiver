import QuiverMutation.BooneDeg.PrimA
import QuiverMutation.IceComp.Oracle

/-!
# BOONEDEG: Boone's uniform degree theorem

`docs/formalization-survey/boonedeg/BLUEPRINT.md` §0, Theorem BD (Boone 1966; Clapham 1967; Lyndon–Schupp IV.7;
Aanderaa–Cohen 1980, Thm 2): there is one finite generating set, one finite list `R₀` of relators and a
computable family of single relators `q e` such that the word problem of `⟨k | R₀ ++ [q e]⟩` is Turing
equivalent to the `e`-th c.e. set `W e = dom φ_e` for every `e`.

* `R₀ ++ [q e] = rels rules (goal e)` (`rels_eq`): the presentation of the tame affine system of part (B);
* `WP ≤ᵀ goal component` (`wp_le_comp`, part (A)) `≤ᵀ W e` (`comp_le_W`, one query);
* `W e ≤ᵀ goal component` (`W_le_comp`) `≤ᵀ WP` (`trivial_iff_connected`, many-one).

Headlines: **`boone_uniform_degree`**, **`boone_uniform`** (with the uniform many-one half),
**`boone_every_ce_degree`** (every c.e. set is Turing equivalent to some `WP(R₀ ++ [q e])`).
-/

namespace BooneDeg

open WordProblem WordProblem.AffineReach Encodable Tang

/-! ### Primitive recursiveness of the relator words -/

section Words

variable {α : Type*} [Primcodable α] {d : ℕ}

theorem primrec_replicate {β : Type*} [Primcodable β] :
    Primrec₂ fun (n : ℕ) (b : β) => List.replicate n b :=
  (Primrec.list_map (Primrec.list_range.comp Primrec.fst) (Primrec.snd.comp Primrec.fst).to₂).of_eq
    fun p => by simp [List.map_const']

theorem primrec_invWord {k : ℕ} : Primrec (invWord : Word k → Word k) :=
  Primrec.list_reverse.comp (Primrec.list_map Primrec.id
    (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.not.comp (Primrec.snd.comp Primrec.snd))).to₂)

theorem primrec_transWord (n : ℕ) : Primrec (transWord (d := d) n) :=
  Primrec.list_flatMap (Primrec.const (List.finRange d))
    (primrec_replicate.comp (primrec_natAbs.comp (Primrec.fin_app.comp Primrec.fst Primrec.snd))
      (Primrec.pair ((Primrec.dom_finite (gTrans (d := d) (n := n))).comp Primrec.snd)
        (primrecPred_nonneg.comp (Primrec.fin_app.comp Primrec.fst Primrec.snd)).decide)).to₂

theorem primrec_labelWord (n : ℕ) : Primrec (labelWord (d := d) n) :=
  Primrec.list_append.comp (Primrec.list_append.comp (primrec_invWord.comp (primrec_transWord n))
    (Primrec.const _)) (primrec_transWord n)

theorem primrec_conjW {k : ℕ} (g : Fin k) {f f' : α → Word k} (hf : Primrec f) (hf' : Primrec f') :
    Primrec fun a => conjW g (f a) (f' a) :=
  Primrec.list_cons.comp (Primrec.const _) (Primrec.list_append.comp hf
    (Primrec.list_cons.comp (Primrec.const _) (primrec_invWord.comp hf')))

theorem primrec_queryWord (n : ℕ) : Primrec (queryWord (d := d) n) :=
  primrec_conjW _ (primrec_labelWord n) (primrec_labelWord n)

end Words

/-! ### The presentations -/

/-- The fixed relators (all relators of `rels rules g` but the last, which is the only one depending on
`g`). -/
noncomputable def R0 : List (Word (Gens 9 rules.length)) := (rels rules 0).dropLast

/-- The varying relator. -/
noncomputable def qW (e : ℕ) : Word (Gens 9 rules.length) := queryWord rules.length (goal e)

theorem rels_eq (g : Vec 9) : rels rules g = R0 ++ [queryWord rules.length g] := by
  unfold R0 rels
  rw [List.dropLast_concat]

theorem rels_goal (e : ℕ) : R0 ++ [qW e] = rels rules (goal e) := (rels_eq (goal e)).symm

theorem primrec_qW : Primrec qW := (primrec_queryWord _).comp primrec_goal

/-- The uniform many-one reduction `W e n ↦` a word. -/
noncomputable def fW (e n : ℕ) : Word (Gens 9 rules.length) := queryWord rules.length (σ (un e) (un n) 0)

theorem primrec_fW : Primrec₂ fW :=
  (primrec_queryWord _).comp (primrec_σ.comp (Primrec.pair (primrec_un.comp Primrec.fst)
    (Primrec.pair (primrec_un.comp Primrec.snd) (Primrec.const 0))))

theorem W_iff_fW (e n : ℕ) : W e n ↔ IsTrivial (R0 ++ [qW e]) (fW e n) := by
  rw [rels_goal, fW, W_iff_connected]
  exact (trivial_iff_connected rules (goal e) _).symm

/-! ### The two reductions -/

theorem wp_le_W (e : ℕ) : TuringReducible (CEFam.chiP (IsTrivial (R0 ++ [qW e]))) (CEFam.chiP (W e)) := by
  rw [rels_goal]
  exact (wp_le_comp rulesC (goal e)).trans (comp_le_W e)

theorem W_le_wp (e : ℕ) : TuringReducible (CEFam.chiP (W e)) (CEFam.chiP (IsTrivial (R0 ++ [qW e]))) := by
  refine (W_le_comp e).trans ?_
  refine IceComp.turing_of_or (qs := fun x : Vec 9 => [queryWord rules.length x])
    (Primrec.list_cons.comp (primrec_queryWord _) (Primrec.const [])) fun x => ?_
  rw [rels_goal]
  simp only [List.mem_singleton, exists_eq_left]
  exact (trivial_iff_connected rules (goal e) x).symm

/-! ### Headlines -/

/-- **Boone's uniform degree theorem** (Boone 1966, Clapham 1967; Lyndon–Schupp, *Combinatorial Group
Theory*, IV.7; Aanderaa–Cohen 1980, Thm 2): one finite set of generators, a fixed finite list of relators
`R₀` and a computable relator family `q`, such that for every `e` the word problem of
`⟨k | R₀ ++ [q e]⟩` is Turing equivalent to `W e = dom φ_e`. -/
theorem boone_uniform_degree :
    ∃ (k : ℕ) (R₀ : List (Word k)) (q : ℕ → Word k), Computable q ∧
      ∀ e, TuringEquivalent (CEFam.chiP (IsTrivial (R₀ ++ [q e]))) (CEFam.chiP (W e)) :=
  ⟨_, R0, qW, primrec_qW.to_comp, fun e => ⟨wp_le_W e, W_le_wp e⟩⟩

/-- **Boone's uniform degree theorem with the uniform many-one half**: additionally a computable
`f` with `W e n ↔ f e n = 1` in `⟨k | R₀ ++ [q e]⟩`. -/
theorem boone_uniform :
    ∃ (k : ℕ) (R₀ : List (Word k)) (q : ℕ → Word k) (f : ℕ → ℕ → Word k), Computable q ∧ Computable₂ f ∧
      ∀ e, TuringEquivalent (CEFam.chiP (IsTrivial (R₀ ++ [q e]))) (CEFam.chiP (W e)) ∧
        ∀ n, W e n ↔ IsTrivial (R₀ ++ [q e]) (f e n) :=
  ⟨_, R0, qW, fW, primrec_qW.to_comp, primrec_fW.to_comp, fun e =>
    ⟨⟨wp_le_W e, W_le_wp e⟩, W_iff_fW e⟩⟩

/-- Every c.e. set is one of the `W e`. -/
theorem re_eq_W {A : ℕ → Prop} (hA : REPred A) : ∃ e, ∀ n, A n ↔ W e n := by
  have hg : Partrec fun n => (Part.assert (A n) fun _ => Part.some ()).map fun _ => (0 : ℕ) :=
    Partrec.map hA (Computable.const 0).to₂
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hg)
  refine ⟨encode c, fun n => ?_⟩
  rw [W, Denumerable.ofNat_encode, hc]
  simp only [Part.map_Dom]
  exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩

/-- **Every c.e. Turing degree is the degree of the word problem of some `⟨k | R₀ ++ [q e]⟩`.** -/
theorem boone_every_ce_degree (A : ℕ → Prop) (hA : REPred A) :
    ∃ e, TuringEquivalent (CEFam.chiP (IsTrivial (R0 ++ [qW e]))) (CEFam.chiP A) := by
  obtain ⟨e, he⟩ := re_eq_W hA
  have : A = W e := funext fun n => propext (he n)
  subst this
  exact ⟨e, wp_le_W e, W_le_wp e⟩

end BooneDeg
