import QuiverMutation.SimpleDesc.PhaseDom
import QuiverMutation.SimpleDesc.PhaseValid
import QuiverMutation.LinN.RootCount

/-!
# PHASE: total-correctness framework of a call (`PHASE-PROOF.md` §2, §5)

`TOk P R Q A o` is the outcome predicate of `PhaseGen.POk` with rejections allowed and **running out of fuel
excluded**. Given the elementary invariant-preservation facts (`ElemT`), the inner loops never run out of fuel when
`6n < F.grow`, `4n² < F.pd`, `n < F.enl`:

* the growth loop (`GI.ins`: the growth vector stays below every dominant vector, Lemma 2.2; at most `6n`
  increments);
* a PD sort (`pdSort_tok`): the component is positive definite (`pd_of_GI`, its stabilized growth vector is
  dominant and not null) and the potential `UGFinite.N` (positive roots pairing positively) drops at every
  firing (`LinN.N_le_sq`: at most `4|C|²` firings);
* the enlargement (`enlarge_tok`): every round occupies a new label of `S`.

Sortedness of the occupied set is tracked through `sortAll` and `enlarge`, so an exhausted phase has all pairings
`≤ 0` on `S` (`ElemT.stop`), and an `indef` report means the occupied set is not PSD (Corollary 2.5,
`growLoop_indef_psd`). `callLoop_trace`: a call runs out of fuel only after `k` consecutive resets.
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset UGFinite

variable {n : ℕ}

/-! ### Outcome predicate -/

/-- Outcome predicate: `P` (continue), `R` (reset), `Q` (stop); rejections allowed; no `oof`. -/
def TOk (P R : Finset (Fin n) → Vec n → Prop) (Q : Vec n → ℤ → Prop) (A : Finset (Fin n)) : PO n → Prop
  | .cont W => P A W
  | .reset W A' => R A' W
  | .stop W ε => Q W ε
  | .rej => True
  | .oof => False

lemma TOk.bind {P P' R : Finset (Fin n) → Vec n → Prop} {Q : Vec n → ℤ → Prop} {A A' : Finset (Fin n)}
    {o : PO n} {f : Vec n → PO n} (ho : TOk P R Q A o) (hf : ∀ W, P A W → TOk P' R Q A' (f W)) :
    TOk P' R Q A' (o.bind f) := by
  cases o with
  | cont W => exact hf W ho
  | stop W ε => exact ho
  | reset W A'' => exact ho
  | rej => trivial
  | oof => exact ho.elim

lemma TOk.mono {P P' R : Finset (Fin n) → Vec n → Prop} {Q : Vec n → ℤ → Prop} {A : Finset (Fin n)}
    {o : PO n} (ho : TOk P R Q A o) (h : ∀ A W, P A W → P' A W) : TOk P' R Q A o := by
  cases o with
  | cont W => exact h _ _ ho
  | stop W ε => exact ho
  | reset W A'' => exact ho
  | rej => trivial
  | oof => exact ho.elim

lemma TOk.ne_oof {P R : Finset (Fin n) → Vec n → Prop} {Q : Vec n → ℤ → Prop} {A : Finset (Fin n)} {o : PO n}
    (h : TOk P R Q A o) : o ≠ .oof := by
  rintro rfl; exact h

lemma chk_cont_eq {c : Ctx n} {X W : Vec n} (h : c.chk X = .cont W) : W = X := by
  unfold Ctx.chk at h; split at h <;> simp_all

/-- Remember the continued total of a height check. -/
lemma TOk.chk_eq {c : Ctx n} {P R : Finset (Fin n) → Vec n → Prop} {Q : Vec n → ℤ → Prop}
    {A : Finset (Fin n)} {X : Vec n} (h : TOk P R Q A (c.chk X)) :
    TOk (fun A W => P A W ∧ W = X) R Q A (c.chk X) := by
  cases hck : c.chk X with
  | cont W => rw [hck] at h; exact ⟨h, chk_cont_eq hck⟩
  | stop W ε => rw [hck] at h; exact h
  | reset W A' => rw [hck] at h; exact h
  | rej => trivial
  | oof => rw [hck] at h; exact h.elim

/-! ### Frame facts and the growth invariant -/

/-- Frame facts of a call context (from `FInv` and `choosePair`). -/
structure CtxOK (c : Ctx n) : Prop where
  diag : ∀ l, c.G l l = 2
  obt : ∀ l m, c.inS l → c.inS m → l ≠ m → c.G l m ≤ 0
  Hpos : 0 < c.H
  hpos : ∀ l, 0 < c.h l

lemma Ctx.gsym (c : Ctx n) (a b : Fin n) : c.G a b = c.G b a := by simp [Ctx.G, symA, add_comm]

lemma CtxOK.obtA {c : Ctx n} (hc : CtxOK c) {A : Finset (Fin n)} (hA : ∀ l ∈ A, c.inS l) : Obt c.G A :=
  fun l hl m hm hlm => hc.obt l m (hA l hl) (hA m hm) hlm

lemma CtxOK.gcmJ {c : Ctx n} (hc : CtxOK c) {C : Finset (Fin n)} (hC : ∀ l ∈ C, c.inS l) : GCM (GJ c C) :=
  ⟨fun a => hc.diag a, fun a b h => hc.obt a b (hC a a.2) (hC b b.2) (fun e => h (Subtype.ext e)),
    fun a b => c.gsym a b⟩

/-- Growth invariant: support, below every dominant vector, stabilized. -/
structure GI (c : Ctx n) (A : Finset (Fin n)) (b : Vec n) : Prop where
  ok : GrowOK c A b
  below : Below c.G A b
  stab : ∀ l ∈ A, 0 ≤ gb c.G b l

lemma GI.empty (c : Ctx n) : GI c ∅ 0 := ⟨GrowOK.empty c, below_empty _, by simp⟩

lemma GI.upd {c : Ctx n} (hc : CtxOK c) {A : Finset (Fin n)} {b : Vec n} (hgi : GI c A b) {j : Fin n}
    (hj : c.inS j) (hjA : j ∉ A) :
    Below c.G (insert j A) (Function.update b j 1) ∧ (∀ m, m ∉ insert j A → Function.update b j 1 m = 0) ∧
      Obt c.G (insert j A) := by
  have hob : Obt c.G (insert j A) := hc.obtA fun l hl => by
    rcases mem_insert.1 hl with rfl | hl; exacts [hj, hgi.ok.inS l hl]
  refine ⟨hgi.below.insert hjA hob, fun m hm => ?_, hob⟩
  have hmj : m ≠ j := fun e => hm (e ▸ mem_insert_self _ _)
  rw [Function.update_of_ne hmj]; exact hgi.ok.zero m (fun h => hm (mem_insert_of_mem h))

lemma GI.ins {c : Ctx n} (hc : CtxOK c) {A : Finset (Fin n)} {b b' : Vec n} (hgi : GI c A b) {j : Fin n}
    (hj : c.inS j) (hjA : j ∉ A) {k : ℕ} (h : growLoop c.G (insert j A) k (Function.update b j 1) = .ok b') :
    GI c (insert j A) b' := by
  obtain ⟨hB, h0, hob⟩ := hgi.upd hc hj hjA
  exact ⟨hgi.ok.insert hj h, (growLoop_below hob hc.diag k _ hB h0).1 b' h, growLoop_stab k _ b' h⟩

lemma GI.indef {c : Ctx n} (hc : CtxOK c) {A : Finset (Fin n)} {b : Vec n} (hgi : GI c A b) {j : Fin n}
    (hj : c.inS j) (hjA : j ∉ A) {k : ℕ} (h : growLoop c.G (insert j A) k (Function.update b j 1) = .indef) :
    ¬ UGStrategy.PSDon c.G (insert j A) := by
  obtain ⟨hB, h0, hob⟩ := hgi.upd hc hj hjA
  exact growLoop_indef_psd (c.gsym) hc.diag hob hB h0 h

lemma GI.grow_ne_oof {c : Ctx n} {A : Finset (Fin n)} {b : Vec n} (hgi : GI c A b) {j : Fin n} {k : ℕ}
    (hk : 6 * n < k) : growLoop c.G (insert j A) k (Function.update b j 1) ≠ .oof := by
  have hb0 : ∀ l, 0 ≤ Function.update b j 1 l := fun l => by
    by_cases hlj : l = j
    · subst hlj; simp
    · rw [Function.update_of_ne hlj]
      by_cases hl : l ∈ A
      · have := hgi.ok.pos l hl; omega
      · rw [hgi.ok.zero l hl]
  refine growLoop_ne_oof k _ (fun l => ?_) ?_
  · by_cases hlj : l = j
    · subst hlj; simp
    · rw [Function.update_of_ne hlj]; exact hgi.ok.le6 l
  · have : ∑ l ∈ insert j A, (6 - Function.update b j 1 l) ≤ ∑ _l ∈ insert j A, (6 : ℤ) :=
      sum_le_sum fun l _ => by have := hb0 l; omega
    have hc : ((insert j A).card : ℤ) ≤ n := by exact_mod_cast (card_le_univ _).trans (by simp)
    rw [sum_const, nsmul_eq_mul] at this
    have : (6 * n : ℤ) < k := by exact_mod_cast hk
    nlinarith

lemma psd_mono {G : Mat n} {A B : Finset (Fin n)} (hAB : A ⊆ B) (h : UGStrategy.PSDon G B) :
    UGStrategy.PSDon G A := fun x hx => h x fun i hi => hx i fun h' => hi (hAB h')

/-- Insertion of a list: growth invariant, no `oof`, and `indef` only for a non-PSD union. -/
lemma insertAll_tok {c : Ctx n} (hc : CtxOK c) {F : Fuel} (hF : 6 * n < F.grow) :
    ∀ (l : List (Fin n)) (A : Finset (Fin n)) (b : Vec n), GI c A b → (∀ i ∈ l, c.inS i) → l.Nodup →
      (∀ i ∈ l, i ∉ A) →
      (∀ b', c.insertAll F l A b = .ok b' → GI c (A ∪ l.toFinset) b') ∧ c.insertAll F l A b ≠ .oof ∧
      (c.insertAll F l A b = .indef → ¬ UGStrategy.PSDon c.G (A ∪ l.toFinset))
  | [], A, b, hgi, _, _, _ => by
    refine ⟨fun b' h => ?_, by simp [Ctx.insertAll], by simp [Ctx.insertAll]⟩
    simp only [Ctx.insertAll, GO.ok.injEq] at h; subst h; simpa using hgi
  | j :: l, A, b, hgi, hl, hnd, hA => by
    have hjS := hl j (List.mem_cons_self ..)
    have hjA := hA j (List.mem_cons_self ..)
    have hnd' := List.nodup_cons.1 hnd
    have e : A ∪ (j :: l).toFinset = insert j A ∪ l.toFinset := by
      rw [List.toFinset_cons, Finset.union_insert, Finset.insert_union]
    unfold Ctx.insertAll
    rcases hg : growLoop c.G (insert j A) F.grow (Function.update b j 1) with b₁ | _ | _
    · have hgi₁ := hgi.ins hc hjS hjA hg
      have ih := insertAll_tok hc hF l (insert j A) b₁ hgi₁ (fun i hi => hl i (List.mem_cons_of_mem _ hi))
        hnd'.2 (fun i hi hiA => by
          rcases mem_insert.1 hiA with rfl | hiA
          · exact hnd'.1 hi
          · exact hA i (List.mem_cons_of_mem _ hi) hiA)
      rw [e]; exact ih
    · refine ⟨fun b' h => by simp at h, by simp, fun _ hpsd => ?_⟩
      exact hgi.indef hc hjS hjA hg (psd_mono (by rw [e]; exact subset_union_left) hpsd)
    · exact absurd hg (hgi.grow_ne_oof hF)

/-! ### Positive definite components -/

lemma Q_GJ (c : Ctx n) (C : Finset (Fin n)) (x : C → ℤ) :
    Q (GJ c C) x x = Q c.G (extC C x) (extC C x) := by
  have hext : ∀ a : C, extC C x a = x a := fun a => by simp [extC, a.2]
  have hext0 : ∀ l, l ∉ C → extC C x l = 0 := fun l hl => by simp [extC, hl]
  symm
  unfold Q
  rw [sum_sub_coe C _ (fun i hi => by simp [hext0 i hi])]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_sub_coe C _ (fun j hj => by rw [hext0 j hj, mul_zero])]
  exact sum_congr rfl fun b _ => by rw [hext, hext]; rfl

/-- **A stabilized component that is not affine is positive definite** (Lemma 2.1). -/
lemma pd_of_GI {c : Ctx n} (hc : CtxOK c) {A : Finset (Fin n)} {b : Vec n} (hgi : GI c A b) {j : Fin n}
    (hj : j ∈ A) (hnaff : ¬ ∀ l ∈ comp c.G A j, gb c.G b l = 0) : PosDefZ (GJ c (comp c.G A j)) := by
  classical
  set C := comp c.G A j
  set M := gcmOn c.G A
  have hCA : C ⊆ A := comp_subset _ _ hj
  have hobA := hc.obtA hgi.ok.inS
  have hM : GCM M := gcm_gcmOn c.gsym (fun l _ => hc.diag l) hobA
  have hsumC : ∀ l ∈ C, ∑ m ∈ C, M l m * b m = gb c.G b l := fun l hl => by
    unfold gb
    rw [← sum_subset (subset_univ C) (fun m _ hm => ?_)]
    · exact sum_congr rfl fun m hm => by simp only [M, gcmOn, if_pos (And.intro (hCA hl) (hCA hm))]
    · by_cases hmA : m ∈ A
      · rw [c.gsym, comp_sep hl hmA hm, zero_mul]
      · rw [hgi.ok.zero m hmA, mul_zero]
  have hpsd : PSDJ M C := by
    have := UGPattern.psd_of_u (K := C) hM b (fun l hl => by have := hgi.ok.pos l (hCA hl); omega)
      (fun l hl => by rw [hsumC l hl]; exact hgi.stab l (hCA hl))
    exact fun x hx => this x hx
  have hconn : CutConn M C := by
    intro B hBC hB hBu
    obtain ⟨x, hx, y, hy, hxy⟩ := comp_cutConn' c.gsym hj B hBC hB hBu
    refine ⟨x, hx, y, hy, ?_⟩
    simp only [M, gcmOn, if_pos (And.intro (hCA (hBC hx)) (hCA (mem_sdiff.1 hy).1))]
    exact hxy
  have hpd : PDon M C := by
    by_contra hnpd
    obtain ⟨d, hd⟩ := exists_affB hM hconn hpsd hnpd
    push Not at hnaff
    obtain ⟨l₀, hl₀, hne⟩ := hnaff
    have hpos : ∀ l ∈ C, 0 ≤ d l * gb c.G b l := fun l hl =>
      mul_nonneg (hd.pos l hl).le (hgi.stab l (hCA hl))
    have hlt : 0 < ∑ l ∈ C, d l * gb c.G b l :=
      lt_of_lt_of_le (mul_pos (hd.pos l₀ hl₀) (lt_of_le_of_ne (hgi.stab l₀ (hCA hl₀)) (Ne.symm hne)))
        (single_le_sum hpos hl₀)
    have hzero : ∑ l ∈ C, d l * gb c.G b l = 0 := by
      have : ∑ l ∈ C, d l * gb c.G b l = ∑ m ∈ C, b m * ∑ l ∈ C, M m l * d l := by
        have e : ∀ l ∈ C, d l * gb c.G b l = d l * ∑ m ∈ C, M l m * b m := fun l hl => by rw [hsumC l hl]
        rw [sum_congr rfl e]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact sum_congr rfl fun m _ => sum_congr rfl fun l _ => by rw [hM.symm]; ring
      rw [this]
      refine sum_eq_zero fun m hm => ?_
      have := hd.null m hm
      unfold gv at this
      rw [← sum_subset (subset_univ C) (fun l _ hl => by rw [hd.supp l hl, mul_zero])] at this
      rw [this, mul_zero]
    omega
  intro x hx
  rw [Q_GJ, ← Q_gcmOn c.G A (fun l hl => by
    have : l ∉ C := fun h => hl (hCA h)
    simp [extC, this])]
  refine hpd _ (fun l hl => by simp [extC, hl]) (fun h => hx (funext fun a => ?_))
  have := congrFun h a
  simpa [extC, a.2] using this

/-! ### Generic invariant framework -/

section Generic

variable (c : Ctx n) (F : Fuel) (P R : Vec n → Finset (Fin n) → Vec n → Prop) (Q : Vec n → ℤ → Prop)

/-- The continuation predicate after sorting the component `C` from `W`. -/
def SortedP (P : Finset (Fin n) → Vec n → Prop) (C : Finset (Fin n)) (W : Vec n) :
    Finset (Fin n) → Vec n → Prop :=
  fun A W' => P A W' ∧ (∀ l ∈ C, c.p W' l ≤ 0) ∧ ∀ l, l ∉ C → W' l = W l

/-- The elementary actions preserve the invariant `P W₀` and never run out of fuel. -/
structure ElemT : Prop where
  fire : ∀ W₀ A W i, P W₀ A W → c.inS i → 0 < c.p W i → TOk (P W₀) (R W₀) Q (insert i A) (c.chk (c.fire W i))
  sweep : ∀ W₀ A W i, P W₀ A W → i ∈ c.posList W₀ → i ∉ A →
    TOk (P W₀) (R W₀) Q (insert i A) (c.chk (c.fire W i))
  aff : ∀ W₀ A b W j, P W₀ A W → GI c A b → j ∈ A → (∀ l ∈ comp c.G A j, gb c.G b l = 0) →
    TOk (SortedP c (P W₀) (comp c.G A j) W) (R W₀) Q A
      (c.affOp (comp c.G A j) (Ctx.marks (comp c.G A j) b) F.corr W)
  stop : ∀ W₀ A W, P W₀ A W → (∀ j, c.inS j → c.p W j ≤ 0) → Q W 1
  indef : ∀ W₀ A W, P W₀ A W → A.Nonempty → (c.posList W₀).toFinset ⊆ A → ¬ UGStrategy.PSDon c.G A →
    R W₀ A W

/-- The inner fuels. -/
structure FuelOK (F : Fuel) (n : ℕ) : Prop where
  grow : 6 * n < F.grow
  pd : 4 * n ^ 2 < F.pd
  enl : n < F.enl

variable {c F P R Q}

lemma sweep_tok (hE : ElemT c F P R Q) (W₀ : Vec n) :
    ∀ (l : List (Fin n)) (A : Finset (Fin n)) (W : Vec n), (∀ i ∈ l, i ∈ c.posList W₀) → l.Nodup →
      (∀ i ∈ l, i ∉ A) → P W₀ A W → TOk (P W₀) (R W₀) Q (A ∪ l.toFinset) (c.sweep l W)
  | [], A, W, _, _, _, hP => by simpa [Ctx.sweep, TOk] using hP
  | i :: l, A, W, hl, hnd, hA, hP => by
    unfold Ctx.sweep
    refine (hE.sweep W₀ A W i hP (hl i (List.mem_cons_self ..)) (hA i (List.mem_cons_self ..))).bind
      fun W' hW' => ?_
    have hnd' := List.nodup_cons.1 hnd
    have := sweep_tok hE W₀ l (insert i A) W' (fun j hj => hl j (List.mem_cons_of_mem _ hj)) hnd'.2
      (fun j hj hjA => by
        rcases Finset.mem_insert.1 hjA with rfl | h
        · exact hnd'.1 hj
        · exact hA j (List.mem_cons_of_mem _ hj) h) hW'
    have e : A ∪ (i :: l).toFinset = insert i A ∪ l.toFinset := by
      rw [List.toFinset_cons, Finset.union_insert, Finset.insert_union]
    rw [e]; exact this

lemma qW_fire' (c : Ctx n) (C : Finset (Fin n)) (W : Vec n) {i : Fin n} (hi : i ∈ C) :
    qW c C (c.fire W i) = UGCharge.fire (GJ c C) (qW c C W) ⟨i, hi⟩ := by
  rw [qW_fire c C W hi c.gsym]; funext a; simp [Affine.fireG, UGCharge.fire]

/-- **PD sort**: no `oof` while the potential is below the fuel. -/
lemma pdSort_tok (hE : ElemT c F P R Q) (W₀ : Vec n) {A C : Finset (Fin n)} (hCA : C ⊆ A)
    (hCS : ∀ l ∈ C, c.inS l) (hgcm : GCM (GJ c C)) (hpd : PosDefZ (GJ c C)) (W : Vec n) :
    ∀ (k : ℕ) (W' : Vec n), P W₀ A W' → (∀ l, l ∉ C → W' l = W l) → N hgcm hpd (qW c C W') < k →
      TOk (SortedP c (P W₀) C W) (R W₀) Q A (c.pdSort C k W')
  | 0, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | k + 1, W', hP, hloc, hk => by
    unfold Ctx.pdSort
    split
    · rename_i hf
      refine ⟨hP, fun l hl => ?_, hloc⟩
      have := List.find?_eq_none.1 hf l (List.mem_finRange l)
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at this
      exact this hl
    · rename_i l hl
      have hl' := List.find?_some hl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hl'
      have h := hE.fire W₀ A W' l hP (hCS l hl'.1) hl'.2
      rw [insert_eq_of_mem (hCA hl'.1)] at h
      refine h.chk_eq.bind fun W'' hW => ?_
      obtain ⟨hW'', he⟩ := hW
      subst he
      refine pdSort_tok hE W₀ hCA hCS hgcm hpd W k _ hW'' (fun m hm => ?_) ?_
      · have hml : m ≠ l := fun e => hm (e ▸ hl'.1)
        simp [Ctx.fire, ev, Pi.single_apply, hml, hloc m hm]
      · have := N_fire hgcm hpd (qW c C W') (i := ⟨l, hl'.1⟩) hl'.2
        rw [← qW_fire' c C W' hl'.1] at this
        omega

lemma sortComp_tok (hc : CtxOK c) (hE : ElemT c F P R Q) (hF : FuelOK F n) (W₀ : Vec n)
    {A : Finset (Fin n)} {b W : Vec n} {j : Fin n} (hgi : GI c A b) (hj : j ∈ A) (hP : P W₀ A W) :
    TOk (SortedP c (P W₀) (comp c.G A j) W) (R W₀) Q A (c.sortComp F (comp c.G A j) b W) := by
  unfold Ctx.sortComp
  split_ifs with haff
  · exact hE.aff W₀ A b W j hP hgi hj haff
  · have hCA := comp_subset c.G A hj
    have hCS : ∀ l ∈ comp c.G A j, c.inS l := fun l hl => hgi.ok.inS l (hCA hl)
    have hgcm := hc.gcmJ hCS
    have hpd := pd_of_GI hc hgi hj haff
    refine pdSort_tok hE W₀ hCA hCS hgcm hpd W F.pd W hP (fun _ _ => rfl) ?_
    have h1 := LinN.N_le_sq hgcm hpd (qW c (comp c.G A j) W)
    have h2 : Fintype.card (comp c.G A j) ≤ n := by
      rw [Fintype.card_coe]; exact (card_le_univ _).trans (by simp)
    have h3 := hF.pd
    have : Fintype.card (comp c.G A j) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left h2 2
    omega

/-- Changes supported on a component do not move the pairings on the rest of `A`. -/
lemma p_local {A : Finset (Fin n)} {j : Fin n} {W W' : Vec n} (hloc : ∀ l, l ∉ comp c.G A j → W' l = W l)
    {m : Fin n} (hm : m ∈ A) (hmC : m ∉ comp c.G A j) : c.p W' m = c.p W m := by
  have key := p_add c W (W' - W) m
  rw [show W + (W' - W) = W' by abel] at key
  rw [key]
  have : ∑ l, (W' - W) l * c.G l m = 0 := sum_eq_zero fun l _ => by
    by_cases hl : l ∈ comp c.G A j
    · rw [c.gsym l m, comp_sep hl hm hmC, mul_zero]
    · simp [hloc l hl]
  rw [this, sub_zero]

lemma sortAll_tok (hc : CtxOK c) (hE : ElemT c F P R Q) (hF : FuelOK F n) (W₀ : Vec n) {A : Finset (Fin n)}
    {b : Vec n} (hgi : GI c A b) :
    ∀ (l : List (Fin n)) (Z : Finset (Fin n)) (W : Vec n), (∀ j ∈ l, j ∈ A) → Z ⊆ A → P W₀ A W →
      (∀ m ∈ Z, c.p W m ≤ 0) →
      TOk (fun A' W' => P W₀ A' W' ∧ ∀ m ∈ Z ∪ l.toFinset.biUnion (comp c.G A), c.p W' m ≤ 0) (R W₀) Q A
        (c.sortAll F A b l W)
  | [], Z, W, _, _, hP, hZ => ⟨hP, by simpa using hZ⟩
  | j :: l, Z, W, hl, hZA, hP, hZ => by
    unfold Ctx.sortAll
    have hj := hl j (List.mem_cons_self ..)
    refine (sortComp_tok hc hE hF W₀ hgi hj hP).bind fun W' hW' => ?_
    obtain ⟨hP', hsrt, hloc⟩ := hW'
    have hZ' : ∀ m ∈ Z ∪ comp c.G A j, c.p W' m ≤ 0 := fun m hm => by
      rcases mem_union.1 hm with hm | hm
      · by_cases hmC : m ∈ comp c.G A j
        · exact hsrt m hmC
        · rw [p_local hloc (hZA hm) hmC]; exact hZ m hm
      · exact hsrt m hm
    have := sortAll_tok hc hE hF W₀ hgi l (Z ∪ comp c.G A j) W' (fun i hi => hl i (List.mem_cons_of_mem _ hi))
      (union_subset hZA (comp_subset _ _ hj)) hP' hZ'
    refine this.mono fun A' W'' hW'' => ?_
    obtain ⟨hP'', hs⟩ := hW''
    refine ⟨hP'', fun m hm => hs m ?_⟩
    simp only [mem_union, List.toFinset_cons, biUnion_insert] at hm ⊢
    tauto

lemma chooseJ_none {A : Finset (Fin n)} {W : Vec n} (h : c.chooseJ A W = none) :
    ∀ j, c.inS j → j ∉ A → c.p W j ≤ 0 := by
  intro j hj hjA
  unfold Ctx.chooseJ at h
  split at h
  · simp at h
  · have := List.find?_eq_none.1 h j (List.mem_finRange j)
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at this
    exact this ⟨hj, hjA⟩

lemma enlarge_tok (hc : CtxOK c) (hE : ElemT c F P R Q) (hF : FuelOK F n) (W₀ : Vec n) :
    ∀ (k : ℕ) (A : Finset (Fin n)) (b W : Vec n), GI c A b → P W₀ A W → (∀ m ∈ A, c.p W m ≤ 0) →
      (c.posList W₀).toFinset ⊆ A → (univ.filter fun j => c.inS j ∧ j ∉ A).card < k →
      ∀ A₀, TOk (P W₀) (R W₀) Q A₀ (c.enlarge F k A b W)
  | 0, _, _, _, _, _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, A, b, W, hgi, hP, hsrt, hpl, hk, A₀ => by
    unfold Ctx.enlarge
    split
    · rename_i hn
      refine hE.stop W₀ A W hP fun j hj => ?_
      by_cases hjA : j ∈ A
      · exact hsrt j hjA
      · exact chooseJ_none hn j hj hjA
    · rename_i j hj
      obtain ⟨hjS, hjA, hjp⟩ := chooseJ_spec hj
      refine (hE.fire W₀ A W j hP hjS hjp).chk_eq.bind fun W₁ hW => ?_
      obtain ⟨hW₁, he⟩ := hW
      subst he
      rcases hg : growLoop c.G (insert j A) F.grow (Function.update b j 1) with b' | _ | _
      · have hgi' := hgi.ins hc hjS hjA hg
        refine (sortComp_tok hc hE hF W₀ hgi' (mem_insert_self j A) hW₁).bind fun W₂ hW₂ => ?_
        obtain ⟨hP₂, hsrt₂, hloc₂⟩ := hW₂
        refine enlarge_tok hc hE hF W₀ k (insert j A) b' W₂ hgi' hP₂ (fun m hm => ?_)
          (hpl.trans (subset_insert _ _)) ?_ A₀
        · by_cases hmC : m ∈ comp c.G (insert j A) j
          · exact hsrt₂ m hmC
          · rw [p_local hloc₂ hm hmC]
            have hmA : m ∈ A := by
              rcases mem_insert.1 hm with rfl | h
              · exact absurd (self_mem_comp _ _ _) hmC
              · exact h
            have hGjm : c.G j m = 0 := comp_sep (self_mem_comp c.G (insert j A) j) hm hmC ▸ c.gsym j m
            rw [Ctx.fire, p_add]
            simp only [ev, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
              ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
            rw [hGjm, mul_zero, sub_zero]; exact hsrt m hmA
        · have hsub : (univ.filter fun i => c.inS i ∧ i ∉ insert j A) ⊂
              (univ.filter fun i => c.inS i ∧ i ∉ A) := by
            refine ⟨fun i hi => ?_, fun h => ?_⟩
            · simp only [mem_filter, mem_univ, true_and, mem_insert, not_or] at hi ⊢
              exact ⟨hi.1, hi.2.2⟩
            · have : j ∈ univ.filter fun i => c.inS i ∧ i ∉ insert j A := h (by simp [hjS, hjA])
              simp at this
          have := card_lt_card hsub
          omega
      · exact hE.indef W₀ _ _ hW₁ ⟨j, mem_insert_self _ _⟩ (hpl.trans (subset_insert _ _))
          (hgi.indef hc hjS hjA hg)
      · exact absurd hg (hgi.grow_ne_oof hF.grow)

/-- **A phase preserves the invariant and never runs out of fuel.** -/
lemma phase_tok (hc : CtxOK c) (hE : ElemT c F P R Q) (hF : FuelOK F n) {W : Vec n} (hP : P W ∅ W) :
    ∃ A, TOk (P W) (R W) Q A (c.phase F W) := by
  unfold Ctx.phase
  split_ifs with h0
  · refine ⟨∅, hE.stop W ∅ W hP fun j hj => ?_⟩
    by_contra hpos
    push Not at hpos
    have : j ∈ c.posList W := by
      simp only [Ctx.posList, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨hj, hpos⟩
    rw [h0] at this; simp at this
  · have hsw := sweep_tok hE W (c.posList W) ∅ W (fun i hi => hi) (posList_nodup W)
      (fun _ _ h => by simp at h) hP
    rw [empty_union] at hsw
    refine ⟨(c.posList W).toFinset, hsw.bind fun W₁ hW₁ => ?_⟩
    have hne : ((c.posList W).toFinset).Nonempty := by
      obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ h0
      exact ⟨i, List.mem_toFinset.2 hi⟩
    obtain ⟨hok, hnoof, hind⟩ := insertAll_tok hc hF.grow (c.posList W) ∅ 0 (GI.empty c)
      (fun i hi => posList_inS hi) (posList_nodup W) (fun _ _ h => by simp at h)
    rw [empty_union] at hind
    rcases hia : c.insertAll F (c.posList W) ∅ 0 with b | _ | _
    · have hgi := hok b hia
      rw [empty_union] at hgi
      have hsa := sortAll_tok hc hE hF W hgi (c.posList W) ∅ W₁ (fun j hj => List.mem_toFinset.2 hj)
        (empty_subset _) hW₁ (by simp)
      refine hsa.bind fun W₂ hW₂' => ?_
      obtain ⟨hW₂, hsrt⟩ := hW₂'
      refine enlarge_tok hc hE hF W F.enl _ b W₂ hgi hW₂ (fun m hm => hsrt m ?_) subset_rfl ?_ _
      · simp only [empty_union, mem_biUnion]
        exact ⟨m, hm, self_mem_comp _ _ _⟩
      · have h1 : (univ.filter fun j => c.inS j ∧ j ∉ (c.posList W).toFinset).card ≤ n :=
          (card_le_univ _).trans (by simp)
        have := hF.enl; omega
    · exact hE.indef W _ W₁ hW₁ hne subset_rfl (hind hia)
    · exact absurd hia hnoof

/-- **A call runs out of fuel only after `k` consecutive resets.** -/
lemma callLoop_trace (hc : CtxOK c) (hE : ElemT c F P R Q) (hF : FuelOK F n)
    (hR : ∀ W₀ A W, R W₀ A W → P W ∅ W) :
    ∀ (k : ℕ) (W : Vec n), P W ∅ W → c.callLoop F k W = .oof →
      ∃ (Ws : ℕ → Vec n) (As : ℕ → Finset (Fin n)), Ws 0 = W ∧ ∀ φ < k, R (Ws φ) (As φ) (Ws (φ + 1))
  | 0, W, _, _ => ⟨fun _ => W, fun _ => ∅, rfl, fun φ h => absurd h (Nat.not_lt_zero _)⟩
  | k + 1, W, hP, hoof => by
    obtain ⟨A, hA⟩ := phase_tok hc hE hF hP
    unfold Ctx.callLoop at hoof
    rcases hph : c.phase F W with ⟨W'⟩ | ⟨W', ε⟩ | ⟨W', A'⟩ | _ | _ <;> rw [hph] at hoof hA
    · simp at hoof
    · simp at hoof
    · obtain ⟨Ws, As, h0, hs⟩ := callLoop_trace hc hE hF hR k W' (hR _ _ _ hA) hoof
      refine ⟨fun φ => Nat.casesOn φ W Ws, fun φ => Nat.casesOn φ A' As, rfl, fun φ hφ => ?_⟩
      rcases φ with _ | φ
      · simp only; rw [h0]; exact hA
      · exact hs φ (by omega)
    · simp at hoof
    · exact hA.elim

end Generic

end QuiverMutation.SimpleDesc.Phase
