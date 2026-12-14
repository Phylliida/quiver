import QuiverMutation.IceComp.DecodeComp

/-!
# Whole-block reachability relative to reachable data (`ICEC-PROOF.md` Lemma 7.2, §9 parity table)

`BRF Y`: `Y` is a whole-block image of `B_P`. Its data `x' = xF Y` must be reachable (`InWD`); if it is, a word
`β₀` reaching `x'` is found by search, and `Y` is accepted iff `Y = Base(T_{β₀}(o''), x')` for one of the finitely
many orientations `o''` reachable together with the base data `x⁰` (the fixed table `S0L`, as in the paper).
**`brf_le_inw`**.
-/

namespace IceComp

open QuiverMutation Tang Matrix Encodable

variable {m : ℕ}

/-- Whole-block moves are involutions on (orientation, data). -/
lemma bst_rev {A : Matrix (Fin m) (Fin m) ℤ} (hA : ∀ i, A i i = 2) :
    ∀ (β : List (Fin m)) (ox : (Fin m → Fin m → ℤ) × (Fin m → ℤ)), bst A (bst A ox β) β.reverse = ox
  | [], _ => rfl
  | i :: β, ox => by
    rw [List.reverse_cons, bst_append]
    show bst A (bst A (bst A (togg ox.1 i, rx A ox.2 i) β) β.reverse) [i] = ox
    rw [bst_rev hA β]
    show (togg (togg ox.1 i) i, rx A (rx A ox.2 i) i) = ox
    refine Prod.ext ?_ ?_
    · funext j l; simp only [togg]; split_ifs <;> simp
    · funext j; simp only [rx, hA]; ring

lemma bst_eq_foldl (A : Matrix (Fin m) (Fin m) ℤ) : ∀ (β : List (Fin m)) (ox : (Fin m → Fin m → ℤ) × (Fin m → ℤ)),
    bst A ox β = β.foldl (fun ox i => (togg ox.1 i, rx A ox.2 i)) ox
  | [], _ => rfl
  | i :: β, ox => bst_eq_foldl A β _

variable {k : ℕ} (R : List (WordProblem.Word k))

/-- Whole-block reachability at the level of `Fin (8m+1)`-matrices. -/
def BRF (Y : Mat (8 * mP R + 1)) : Prop :=
  ∃ β : List (Fin (mP R)), Y = Matrix.reindex (eqv _) (eqv _) (gmutateSeq (bw β) (BI R))

/-- The data row of a matrix. -/
def xF (Y : Mat (8 * mP R + 1)) : Fin (mP R) → ℤ := fun j => Y (Fin.last _) (eqv _ (some (j, 0)))

lemma xF_base (o : Fin (mP R) → Fin (mP R) → ℤ) (x : Fin (mP R) → ℤ) :
    xF R (Matrix.reindex (eqv _) (eqv _) (baseM (AP R) (LP R) o x)) = x := by
  funext j
  simp [xF, Matrix.reindex_apply, ← eqv_none, baseM, uu]

open Classical in
/-- The orientations reachable together with the base data (a fixed finite table). -/
noncomputable def S0L : List (Fin (mP R) → Fin (mP R) → ℤ) :=
  ((allBits (mP R)).filter fun π => ∃ γ, bst (AP R) (oP (mP R), xP R) γ = (oπ (oP (mP R)) π, xP R)).map
    (oπ (oP (mP R)))

lemma mem_S0L (o'' : Fin (mP R) → Fin (mP R) → ℤ) :
    o'' ∈ S0L R ↔ ∃ γ, bst (AP R) (oP (mP R), xP R) γ = (o'', xP R) := by
  classical
  constructor
  · intro h
    obtain ⟨π, hπ, rfl⟩ := List.mem_map.1 h
    exact of_decide_eq_true (List.mem_filter.1 hπ).2
  · rintro ⟨γ, hγ⟩
    obtain ⟨π, hπ⟩ := bst_oπ (AP R) (oP_diag (mP R)) γ (fun _ => false) (xP R)
    rw [oπ_false] at hπ
    have h1 : o'' = oπ (oP (mP R)) π := by rw [← hπ, hγ]
    refine List.mem_map.2 ⟨π, List.mem_filter.2 ⟨mem_allBits _ π, decide_eq_true ⟨γ, ?_⟩⟩, h1.symm⟩
    rw [hγ, h1]

/-- The acceptance test for a found `β₀`. -/
def accB (Y : Mat (8 * mP R + 1)) (β₀ : List (Fin (mP R))) : Prop :=
  ∃ o'' ∈ S0L R, Y = Matrix.reindex (eqv _) (eqv _)
    (baseM (AP R) (LP R) (bst (AP R) (o'', xP R) β₀).1 (xF R Y))

lemma BRF_iff (Y : Mat (8 * mP R + 1)) : BRF R Y ↔ ∃ β : List (Fin (mP R)), Y = Matrix.reindex (eqv _) (eqv _)
    (baseM (AP R) (LP R) (bst (AP R) (oP (mP R), xP R) β).1 (bst (AP R) (oP (mP R), xP R) β).2) := by
  simp only [BRF, BI, bw_base (pairHyp R) _ (oP (mP R), xP R) (isOrient_oP _)]

lemma inWD_of_BRF {Y : Mat (8 * mP R + 1)} (h : BRF R Y) : InWD R (xF R Y) := by
  obtain ⟨β, hβ⟩ := (BRF_iff R Y).1 h
  exact ⟨β, by rw [hβ, xF_base]⟩

lemma bst_snd (A : Matrix (Fin m) (Fin m) ℤ) : ∀ (β : List (Fin m)) (o o' : Fin m → Fin m → ℤ) (x : Fin m → ℤ),
    (bst A (o, x) β).2 = (bst A (o', x) β).2
  | [], _, _, _ => rfl
  | i :: β, o, o', x => bst_snd A β (togg o i) (togg o' i) (rx A x i)

/-- **Parity table** (Lemma 7.2): given `β₀` reaching the data of `Y`, `Y` is block-reachable iff it passes `accB`. -/
theorem BRF_iff_acc {Y : Mat (8 * mP R + 1)} {β₀ : List (Fin (mP R))}
    (h₀ : (bst (AP R) (oP (mP R), xP R) β₀).2 = xF R Y) : BRF R Y ↔ accB R Y β₀ := by
  have hA : ∀ i, AP R i i = 2 := (pairHyp R).diag
  rw [BRF_iff]
  constructor
  · rintro ⟨β, hβ⟩
    have hx : (bst (AP R) (oP (mP R), xP R) β).2 = xF R Y := by rw [hβ, xF_base]
    set γ := β ++ β₀.reverse
    have hβ₀ : bst (AP R) (oP (mP R), xP R) β₀ = ((bst (AP R) (oP (mP R), xP R) β₀).1, xF R Y) := Prod.ext rfl h₀
    have hβp : bst (AP R) (oP (mP R), xP R) β = ((bst (AP R) (oP (mP R), xP R) β).1, xF R Y) := Prod.ext rfl hx
    have hγ2 : (bst (AP R) (oP (mP R), xP R) γ).2 = xP R := by
      rw [bst_append, hβp, bst_snd (AP R) β₀.reverse _ (bst (AP R) (oP (mP R), xP R) β₀).1, ← hβ₀, bst_rev hA]
    have hγ : bst (AP R) (oP (mP R), xP R) γ = ((bst (AP R) (oP (mP R), xP R) γ).1, xP R) := Prod.ext rfl hγ2
    refine ⟨(bst (AP R) (oP (mP R), xP R) γ).1, (mem_S0L R _).2 ⟨γ, hγ⟩, ?_⟩
    have key : bst (AP R) ((bst (AP R) (oP (mP R), xP R) γ).1, xP R) β₀ = bst (AP R) (oP (mP R), xP R) β := by
      rw [← hγ, ← bst_append, List.append_assoc, bst_append, bst_append]
      have := bst_rev hA β₀.reverse (bst (AP R) (oP (mP R), xP R) β)
      rwa [List.reverse_reverse] at this
    rw [key, ← hx]; exact hβ
  · rintro ⟨o'', ho'', hY⟩
    obtain ⟨γ, hγ⟩ := (mem_S0L R o'').1 ho''
    refine ⟨γ ++ β₀, ?_⟩
    have e : bst (AP R) (oP (mP R), xP R) (γ ++ β₀) = bst (AP R) (o'', xP R) β₀ := by rw [bst_append, hγ]
    rw [e]
    have e2 : (bst (AP R) (o'', xP R) β₀).2 = xF R Y := by rw [bst_snd (AP R) β₀ o'' (oP (mP R))]; exact h₀
    rw [e2]; exact hY

/-! ### Computability -/

section Comp

variable {n : ℕ}

lemma primrec_togg : Primrec fun p : (Fin n → Fin n → ℤ) × Fin n => togg p.1 p.2 := by
  refine primrec_finFun fun j => primrec_finFun fun l => ?_
  have hojl : Primrec fun p : (Fin n → Fin n → ℤ) × Fin n => p.1 j l :=
    Primrec.fin_app.comp (Primrec.fin_app.comp Primrec.fst (Primrec.const j)) (Primrec.const l)
  exact (Primrec.ite (PrimrecPred.or (Primrec.eq.comp (Primrec.const j) Primrec.snd)
    (Primrec.eq.comp (Primrec.const l) Primrec.snd)) (primrec_int_neg.comp hojl) hojl).of_eq fun p => rfl

lemma primrec_rx (A : Matrix (Fin n) (Fin n) ℤ) : Primrec fun p : (Fin n → ℤ) × Fin n => rx A p.1 p.2 := by
  refine primrec_finFun fun j => ?_
  exact (Primrec.int_sub (Primrec.fin_app.comp Primrec.fst (Primrec.const j))
    (Primrec.int_mul (Primrec.fin_app.comp (Primrec.fin_app.comp (Primrec.const (A : Fin n → Fin n → ℤ))
      Primrec.snd) (Primrec.const j)) (Primrec.fin_app.comp Primrec.fst Primrec.snd))).of_eq fun p => rfl

lemma primrec_bst (A : Matrix (Fin n) (Fin n) ℤ) :
    Primrec fun p : ((Fin n → Fin n → ℤ) × (Fin n → ℤ)) × List (Fin n) => bst A p.1 p.2 := by
  have hh : Primrec₂ fun (_ : ((Fin n → Fin n → ℤ) × (Fin n → ℤ)) × List (Fin n))
      (q : ((Fin n → Fin n → ℤ) × (Fin n → ℤ)) × Fin n) => ((togg q.1.1 q.2, rx A q.1.2 q.2) :
        (Fin n → Fin n → ℤ) × (Fin n → ℤ)) :=
    (Primrec.pair (primrec_togg.comp (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))) ((primrec_rx A).comp (Primrec.pair
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)))).to₂
  exact (Primrec.list_foldl Primrec.snd Primrec.fst hh).of_eq fun p => (bst_eq_foldl A p.2 p.1).symm

end Comp

/-- Data and orientation reached from the base by `β`. -/
def bstD (β : List (Fin (mP R))) : (Fin (mP R) → Fin (mP R) → ℤ) × (Fin (mP R) → ℤ) :=
  bst (AP R) (oP (mP R), xP R) β

set_option maxHeartbeats 1000000 in
lemma primrec_bstD : Primrec (bstD R) :=
  ((primrec_bst (AP R)).comp (Primrec.pair (Primrec.const ((oP (mP R), xP R) :
    (Fin (mP R) → Fin (mP R) → ℤ) × (Fin (mP R) → ℤ))) Primrec.id)).of_eq fun β => rfl

lemma primrec_xF : Primrec (xF R) :=
  primrec_finFun fun j => (Primrec.fin_app.comp (Primrec.fin_app.comp Primrec.id (Primrec.const _))
    (Primrec.const _)).of_eq fun Y => rfl

lemma primrec_reBase : Primrec fun p : (Fin (mP R) → Fin (mP R) → ℤ) × (Fin (mP R) → ℤ) =>
    (Matrix.reindex (eqv _) (eqv _) (baseM (AP R) (LP R) p.1 p.2) : Mat (8 * mP R + 1)) := by
  refine primrec_finFun fun i => primrec_finFun fun j => ?_
  show Primrec fun p : (Fin (mP R) → Fin (mP R) → ℤ) × (Fin (mP R) → ℤ) =>
    baseM (AP R) (LP R) p.1 p.2 ((eqv (mP R)).symm i) ((eqv (mP R)).symm j)
  generalize (eqv (mP R)).symm i = u
  generalize (eqv (mP R)).symm j = v
  rcases u with _ | ⟨i1, a⟩ <;> rcases v with _ | ⟨j1, b⟩
  · exact Primrec.const 0
  · exact (Primrec.int_mul (Primrec.fin_app.comp Primrec.snd (Primrec.const j1)) (Primrec.const (uu b))).of_eq
      fun p => rfl
  · exact (primrec_int_neg.comp (Primrec.int_mul (Primrec.fin_app.comp Primrec.snd (Primrec.const i1))
      (Primrec.const (uu a)))).of_eq fun p => rfl
  · by_cases hij : i1 = j1
    · exact (Primrec.const 0).of_eq fun p => by simp [baseM, hij]
    · exact (Primrec.int_mul (Primrec.fin_app.comp (Primrec.fin_app.comp Primrec.fst (Primrec.const i1))
        (Primrec.const j1)) (Primrec.const (eps a * eps b * Mv (LP R) (AP R i1 j1) a b))).of_eq
        fun p => by simp [baseM, hij]; ring

open Classical in
/-- One step of the search for `β₀`. -/
noncomputable def srchB (Y : Mat (8 * mP R + 1)) (n : ℕ) : Option Bool :=
  (decode (α := List (Fin (mP R))) n).bind fun β₀ =>
    if (bstD R β₀).2 = xF R Y then some (decide (accB R Y β₀)) else none

lemma primrec_accRel : PrimrecRel fun (o'' : Fin (mP R) → Fin (mP R) → ℤ)
    (q : Mat (8 * mP R + 1) × List (Fin (mP R))) =>
      q.1 = (Matrix.reindex (eqv _) (eqv _) (baseM (AP R) (LP R) (bst (AP R) (o'', xP R) q.2).1 (xF R q.1)) :
        Mat (8 * mP R + 1)) := by
  have h1 : Primrec fun p : (Fin (mP R) → Fin (mP R) → ℤ) × Mat (8 * mP R + 1) × List (Fin (mP R)) =>
      (bst (AP R) (p.1, xP R) p.2.2).1 :=
    Primrec.fst.comp ((primrec_bst (AP R)).comp (Primrec.pair (Primrec.pair Primrec.fst
      (Primrec.const (xP R))) (Primrec.snd.comp Primrec.snd)))
  have h2 : Primrec fun p : (Fin (mP R) → Fin (mP R) → ℤ) × Mat (8 * mP R + 1) × List (Fin (mP R)) =>
      xF R p.2.1 := (primrec_xF R).comp (Primrec.fst.comp Primrec.snd)
  have h3 : Primrec fun p : (Fin (mP R) → Fin (mP R) → ℤ) × Mat (8 * mP R + 1) × List (Fin (mP R)) =>
      (Matrix.reindex (eqv _) (eqv _) (baseM (AP R) (LP R) (bst (AP R) (p.1, xP R) p.2.2).1 (xF R p.2.1)) :
        Mat (8 * mP R + 1)) := (primrec_reBase R).comp (Primrec.pair h1 h2)
  exact Primrec.eq.comp (Primrec.fst.comp Primrec.snd) h3

open Classical in
lemma primrec_srchB : Primrec₂ (srchB R) := by
  have hP : PrimrecPred fun q : Mat (8 * mP R + 1) × List (Fin (mP R)) => accB R q.1 q.2 :=
    ((PrimrecRel.exists_mem_list (primrec_accRel R)).comp (Primrec.const (S0L R)) Primrec.id).of_eq
      fun q => Iff.rfl
  have hacc : Primrec fun q : Mat (8 * mP R + 1) × List (Fin (mP R)) => decide (accB R q.1 q.2) := hP.decide
  have hb : Primrec fun q : (Mat (8 * mP R + 1) × ℕ) × List (Fin (mP R)) => (bstD R q.2).2 :=
    Primrec.snd.comp ((primrec_bstD R).comp Primrec.snd)
  have hx : Primrec fun q : (Mat (8 * mP R + 1) × ℕ) × List (Fin (mP R)) => xF R q.1.1 :=
    (primrec_xF R).comp (Primrec.fst.comp Primrec.fst)
  have hc : PrimrecPred fun q : (Mat (8 * mP R + 1) × ℕ) × List (Fin (mP R)) =>
      (bstD R q.2).2 = xF R q.1.1 := Primrec.eq.comp hb hx
  have hs : Primrec fun q : (Mat (8 * mP R + 1) × ℕ) × List (Fin (mP R)) =>
      (some (decide (accB R q.1.1 q.2)) : Option Bool) :=
    Primrec.option_some.comp (hacc.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))
  have hstep : Primrec fun q : (Mat (8 * mP R + 1) × ℕ) × List (Fin (mP R)) =>
      (if (bstD R q.2).2 = xF R q.1.1 then some (decide (accB R q.1.1 q.2)) else none :
        Option Bool) :=
    Primrec.ite hc hs (Primrec.const none)
  exact (Primrec.option_bind (Primrec.decode.comp Primrec.snd) hstep.to₂).of_eq fun p => rfl

/-- The final stage of the block decision. -/
noncomputable def gB (Y : Mat (8 * mP R + 1)) (s : Bool) : Part Bool :=
  cond s (Nat.rfindOpt (srchB R Y)) (Part.some false)

/-- **Block reachability ≤_T reachability of the data** (`ICEC-PROOF.md` §9, with the parity table `S0L`). -/
theorem brf_le_inw : TuringReducible (CEFam.chiP (BRF R)) (CEFam.chiP (InWD R)) := by
  classical
  have hg : Partrec₂ (gB R) :=
    Partrec.cond Computable.snd (Partrec.rfindOpt ((primrec_srchB R).to_comp.comp
      (Computable.fst.comp Computable.fst) Computable.snd).to₂) (Computable.const _).partrec
  refine turing_of_fold (β := Fin (mP R) → ℤ) (γ := Unit) (σ := Bool) (fun x' => decide (InWD R x'))
    (fun q => by simp) (fun _ => [()]) (fun _ => false) (fun Y _ _ => xF R Y) (fun _ _ _ ans => ans) (gB R)
    (Computable.const _) (Computable.const _) ((primrec_xF R).comp Primrec.fst).to_comp
    (Computable.snd.comp (Computable.snd.comp Computable.snd)) hg fun Y => ?_
  simp only [ofold, List.foldl_cons, List.foldl_nil]
  by_cases hW : InWD R (xF R Y)
  · rw [decide_eq_true hW]
    obtain ⟨β₁, hβ₁⟩ := hW
    have hdom : (Nat.rfindOpt (srchB R Y)).Dom := by
      rw [Nat.rfindOpt_dom]
      refine ⟨encode β₁, decide (accB R Y β₁), ?_⟩
      simp only [srchB, encodek, Option.bind_some]
      rw [if_pos (show (bstD R β₁).2 = xF R Y from hβ₁)]; rfl
    obtain ⟨b, hb⟩ := Part.dom_iff_mem.1 hdom
    refine ⟨b, hb, ?_⟩
    obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hb
    simp only [srchB] at hn
    rcases hd : decode (α := List (Fin (mP R))) n with _ | β₀
    · rw [hd] at hn; simp at hn
    · rw [hd, Option.bind_some] at hn
      split_ifs at hn with h0
      · simp at hn; subst hn
        rw [decide_eq_true_iff, BRF_iff_acc R h0]
      · simp at hn
  · rw [decide_eq_false hW]
    exact ⟨false, Part.mem_some _, by simp only [Bool.false_eq_true, false_iff]; exact fun h => hW (inWD_of_BRF R h)⟩

end IceComp
