import QuiverMutation.BooneDeg.Decide
import QuiverMutation.Tang.IntPrimrec
import QuiverMutation.CEFam.Turing

/-!
# BOONEDEG, part B6: the goal component is computable from one `W e` query

* primitive recursiveness of integer division/remainder by positive constants, of points of `ℤ⁹`
  (`primrec_mk9`), of the step of `U` (`stepB_eq`, `primrec_stepB`), of `F`, `F'`, `Φ`, `endP`, `un`, `unInv`;
* **`comp_le_W`**: `chiP (Connected rules · (goal e)) ≤ᵀ chiP (W e)` (one oracle query);
* **`W_le_comp`**: `W e ≤ᵀ` the goal component (many-one, `W_iff_connected`).
-/

namespace BooneDeg

open WordProblem WordProblem.AffineReach Encodable Tang

/-- Decoding with the `Primcodable` instance of `Vec 9` (the one used by `CEFam.chi`). -/
local notation "dec9" => @decode (Vec 9) Primcodable.toEncodable
/-- Encoding with the `Primcodable` instance of `Vec 9`. -/
local notation "enc9" => @encode (Vec 9) Primcodable.toEncodable

/-! ### Integers -/

theorem primrec_toNatInt : Primrec fun x : ℤ => ((x.toNat : ℕ) : ℤ) :=
  primrec_int_ofNat.comp primrec_int_toNat

theorem primrecPred_nonneg : PrimrecPred fun x : ℤ => 0 ≤ x :=
  (Primrec.eq.comp primrec_toNatInt Primrec.id).of_eq fun x => by
    simp only [id]
    constructor
    · intro h; rw [← h]; exact Int.natCast_nonneg _
    · intro h; exact Int.toNat_of_nonneg h

theorem int_div_formula (m : ℕ) (hm : 0 < m) (x : ℤ) :
    x / (m : ℤ) = if 0 ≤ x then ((x.toNat / m : ℕ) : ℤ) else -(((-x - 1).toNat / m : ℕ) : ℤ) - 1 := by
  split_ifs with hx
  · rw [Int.natCast_div, Int.toNat_of_nonneg hx]
  · have hk : (((-x - 1).toNat : ℕ) : ℤ) = -x - 1 := Int.toNat_of_nonneg (by omega)
    set k := (-x - 1).toNat
    have hdiv : (k : ℤ) = (m : ℤ) * ((k / m : ℕ) : ℤ) + ((k % m : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod k m).symm
    have hmod : k % m < m := Nat.mod_lt _ hm
    have hm' : (0 : ℤ) < m := by exact_mod_cast hm
    refine ((Int.ediv_emod_unique (r := (m : ℤ) - 1 - ((k % m : ℕ) : ℤ)) hm').2 ⟨?_, ?_, ?_⟩).1
    · linarith
    · have : ((k % m : ℕ) : ℤ) < m := by exact_mod_cast hmod
      linarith
    · have : (0 : ℤ) ≤ ((k % m : ℕ) : ℤ) := Int.natCast_nonneg _
      linarith

theorem primrec_int_div (m : ℕ) (hm : 0 < m) : Primrec fun x : ℤ => x / (m : ℤ) := by
  refine (Primrec.ite primrecPred_nonneg
    (primrec_int_ofNat.comp (Primrec.nat_div.comp primrec_int_toNat (Primrec.const m)))
    (Primrec.int_sub (Primrec.int_neg (primrec_int_ofNat.comp (Primrec.nat_div.comp
      (primrec_int_toNat.comp (Primrec.int_sub (Primrec.int_neg Primrec.id) (Primrec.const 1))) (Primrec.const m))))
      (Primrec.const 1))).of_eq fun x => (int_div_formula m hm x).symm

theorem primrec_int_mod (m : ℕ) (hm : 0 < m) : Primrec fun x : ℤ => x % (m : ℤ) :=
  (Primrec.int_sub Primrec.id (Primrec.int_mul (Primrec.const (m : ℤ)) (primrec_int_div m hm))).of_eq
    fun x => (Int.emod_def x m).symm

theorem primrec_natAbs : Primrec Int.natAbs :=
  (Primrec.nat_add.comp primrec_int_toNat (primrec_int_toNat.comp (Primrec.int_neg Primrec.id))).of_eq
    fun x => by simp only [id]; omega

theorem primrec_divMz : Primrec fun x : ℤ => x / Mz := primrec_int_div _ (M_pos T)
theorem primrec_modMz : Primrec fun x : ℤ => x % Mz := primrec_int_mod _ (M_pos T)
theorem primrec_div3 : Primrec fun x : ℤ => x / 3 := primrec_int_div 3 (by norm_num)
theorem primrec_mod3 : Primrec fun x : ℤ => x % 3 := primrec_int_mod 3 (by norm_num)

/-! ### Points -/

theorem primrec_app (i : Fin 9) : Primrec fun x : Vec 9 => x i :=
  Primrec.fin_app.comp Primrec.id (Primrec.const i)

section Mk9
variable {α : Type*} [Primcodable α]

theorem primrec_mk9 {f0 f1 f2 f3 f4 f5 f6 f7 f8 : α → ℤ} (h0 : Primrec f0) (h1 : Primrec f1)
    (h2 : Primrec f2) (h3 : Primrec f3) (h4 : Primrec f4) (h5 : Primrec f5) (h6 : Primrec f6)
    (h7 : Primrec f7) (h8 : Primrec f8) :
    Primrec fun a => mk9 (f0 a) (f1 a) (f2 a) (f3 a) (f4 a) (f5 a) (f6 a) (f7 a) (f8 a) := by
  have : Primrec₂ fun (j : Fin 9) (a : α) => mk9 (f0 a) (f1 a) (f2 a) (f3 a) (f4 a) (f5 a) (f6 a) (f7 a) (f8 a) j := by
    refine Primrec.fin_curry₁.2 fun j => ?_
    fin_cases j
    exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8]
  exact Primrec.fin_curry.2 (this.comp Primrec.snd Primrec.fst)

theorem primrecPred_eqc {f : α → ℤ} (hf : Primrec f) (k : ℤ) : PrimrecPred fun a => f a = k :=
  Primrec.eq.comp hf (Primrec.const k)

theorem primrecPred_eqf {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) : PrimrecPred fun a => f a = g a :=
  Primrec.eq.comp hf hg

end Mk9

/-! ### The step of `U` -/

/-- The table of `U` with directions as booleans (`true` = right). -/
noncomputable def δt (a b : ℕ) : Option (ℕ × Bool) :=
  (U.δ a b).map fun cd => (cd.1, decide (cd.2 = Turing.Dir.right))

/-- The table as one list (index `a * M + b`). -/
noncomputable def tbl : List (Option (ℕ × Bool)) :=
  (List.range (U.M * U.M)).map fun k => δt (k / U.M) (k % U.M)

theorem tbl_get {a b : ℕ} (ha : a < U.M) (hb : b < U.M) : tbl.getD (a * U.M + b) none = δt a b := by
  have hpos : 0 < U.M := U.M_pos
  have hlt : a * U.M + b < U.M * U.M := by nlinarith
  rw [tbl, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
  simp only [Option.map_some, Option.getD_some]
  congr 1
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hb, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

/-- The step of `U`, through the table. -/
noncomputable def stepB (p : ℤ × ℤ) : Option (ℤ × ℤ) :=
  (tbl.getD ((p.1 % Mz).toNat * U.M + (p.2 % Mz).toNat) none).map fun cr =>
    if cr.2 = true then (p.1 / Mz * Mz ^ 2 + cr.1, p.2 / Mz) else (p.1 / Mz, p.2 / Mz * Mz ^ 2 + cr.1)

theorem stepB_eq (p : ℤ × ℤ) : stepB p = U.step p := by
  have hM : (0 : ℤ) < Mz := Mz_pos
  have ha : (p.1 % Mz).toNat < U.M := by
    have := Int.emod_lt_of_pos p.1 hM; have := Int.emod_nonneg p.1 hM.ne'
    change (p.1 % Mz).toNat < M T; unfold Mz at *; omega
  have hb : (p.2 % Mz).toNat < U.M := by
    have := Int.emod_lt_of_pos p.2 hM; have := Int.emod_nonneg p.2 hM.ne'
    change (p.2 % Mz).toNat < M T; unfold Mz at *; omega
  rw [stepB, tbl_get ha hb, δt, ModMachine.step]
  change _ = match U.δ (p.1 % Mz).toNat (p.2 % Mz).toNat with
    | none => none
    | some (c, .right) => some (p.1 / Mz * Mz ^ 2 + c, p.2 / Mz)
    | some (c, .left) => some (p.1 / Mz, p.2 / Mz * Mz ^ 2 + c)
  rcases U.δ (p.1 % Mz).toNat (p.2 % Mz).toNat with _ | ⟨c, _ | _⟩ <;> simp

theorem primrec_stepB : Primrec stepB := by
  have hidx : Primrec fun p : ℤ × ℤ => (p.1 % Mz).toNat * U.M + (p.2 % Mz).toNat :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (primrec_int_toNat.comp (primrec_modMz.comp Primrec.fst))
      (Primrec.const _)) (primrec_int_toNat.comp (primrec_modMz.comp Primrec.snd))
  have hget : Primrec fun p : ℤ × ℤ => tbl.getD ((p.1 % Mz).toNat * U.M + (p.2 % Mz).toNat) none :=
    (Primrec.list_getD none).comp (Primrec.const tbl) hidx
  refine Primrec.option_map hget ?_
  have h1 : Primrec fun q : (ℤ × ℤ) × (ℕ × Bool) => q.1.1 / Mz := primrec_divMz.comp (Primrec.fst.comp Primrec.fst)
  have h2 : Primrec fun q : (ℤ × ℤ) × (ℕ × Bool) => q.1.2 / Mz := primrec_divMz.comp (Primrec.snd.comp Primrec.fst)
  have hc : Primrec fun q : (ℤ × ℤ) × (ℕ × Bool) => ((q.2.1 : ℕ) : ℤ) :=
    primrec_int_ofNat.comp (Primrec.fst.comp Primrec.snd)
  exact Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const true))
    (Primrec.pair (Primrec.int_add (Primrec.int_mul h1 (Primrec.const _)) hc) h2)
    (Primrec.pair h1 (Primrec.int_add (Primrec.int_mul h2 (Primrec.const _)) hc))

theorem primrec_Ustep : Primrec U.step := primrec_stepB.of_eq stepB_eq

/-! ### The step function and the runs -/

theorem primrec_F : Primrec F := by
  have c := primrec_app
  have E := fun i k => primrecPred_eqc (c i) k
  have Ef := fun i j => primrecPred_eqf (c i) (c j)
  have K := fun (k : ℤ) => (Primrec.const k : Primrec fun _ : Vec 9 => k)
  have dM := fun i => primrec_divMz.comp (c i)
  have d3 := fun i => primrec_div3.comp (c i)
  have mM := fun i => primrec_modMz.comp (c i)
  have m3 := fun i => primrec_mod3.comp (c i)
  unfold F
  refine Primrec.ite (E 0 0) (Primrec.ite ((E 1 0).and ((E 2 0).and ((Ef 3 4).and ((Ef 5 6).and (Ef 7 8)))))
    (Primrec.option_some.comp (primrec_mk9 (K 1) (K s0) (K c0) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8)))
    (Primrec.const none)) ?_
  refine Primrec.ite (E 0 1) (Primrec.ite (primrecPred_eqc (mM 2) c0)
    (Primrec.ite (primrecPred_eqc (m3 3) 1)
      (Primrec.option_some.comp (primrec_mk9 (K 1) (c 1)
        (Primrec.int_add (Primrec.int_mul (K _) (dM 2)) (K _)) (d3 3) (c 4) (c 5) (c 6) (c 7) (c 8)))
      (Primrec.ite (E 3 0)
        (Primrec.option_some.comp (primrec_mk9 (K 2) (c 1)
          (Primrec.int_add (Primrec.int_mul (K _) (dM 2)) (K _)) (K 0) (c 4) (c 5) (c 6) (c 7) (c 8)))
        (Primrec.const none)))
    (Primrec.const none)) ?_
  refine Primrec.ite (E 0 2) (Primrec.ite (E 3 0)
    (Primrec.ite (E 5 0)
      (Primrec.option_some.comp (primrec_mk9 (K 3) (c 1) (c 2) (K 0) (c 4) (K 0) (c 6) (c 7) (c 8)))
      (Primrec.ite ((primrecPred_eqc (mM 2) c0).and (primrecPred_eqc (m3 5) 1))
        (Primrec.option_some.comp (primrec_mk9 (K 2) (c 1)
          (Primrec.int_add (Primrec.int_mul (K _) (dM 2)) (K _)) (K 0) (c 4) (d3 5) (c 6) (c 7) (c 8)))
        (Primrec.const none)))
    (Primrec.const none)) ?_
  refine Primrec.ite (E 0 3) (Primrec.ite ((E 3 0).and (E 5 0))
    (Primrec.ite (primrecPred_eqc (m3 7) 1)
      (Primrec.option_map (primrec_Ustep.comp (Primrec.pair (c 1) (c 2)))
        (show Primrec₂ fun (x : Vec 9) (p : ℤ × ℤ) => mk9 3 p.1 p.2 0 (x 4) 0 (x 6) (x 7 / 3) (x 8) from
          primrec_mk9 (Primrec.const 3) (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
            (Primrec.const 0) ((c 4).comp Primrec.fst) (Primrec.const 0) ((c 6).comp Primrec.fst)
            ((d3 7).comp Primrec.fst) ((c 8).comp Primrec.fst)))
      (Primrec.ite ((E 1 0).and ((E 2 0).and (E 7 0)))
        (Primrec.option_some.comp (primrec_mk9 (K 4) (K 0) (K 0) (K 0) (c 4) (K 0) (c 6) (K 0) (c 8)))
        (Primrec.const none)))
    (Primrec.const none)) ?_
  refine Primrec.ite (E 0 4) (Primrec.ite ((E 1 0).and ((E 2 0).and ((E 3 0).and ((E 5 0).and (E 7 0)))))
    (Primrec.ite (primrecPred_eqc (m3 6) 1)
      (Primrec.option_some.comp (primrec_mk9 (K 4) (K 0) (K 0) (K 0) (c 4) (K 0) (d3 6) (K 0) (c 8)))
      (Primrec.ite ((E 6 0).and (primrecPred_eqc (m3 8) 1))
        (Primrec.option_some.comp (primrec_mk9 (K 4) (K 0) (K 0) (K 0) (c 4) (K 0) (K 0) (K 0) (d3 8)))
        (Primrec.const none)))
    (Primrec.const none)) (Primrec.const none)

theorem primrec_F' : Primrec F' := Primrec.option_getD.comp primrec_F Primrec.id

theorem primrec_wph : Primrec wph := by
  unfold wph
  exact Primrec.ite (primrecPred_eqc Primrec.id 0) (Primrec.const 4)
    (Primrec.ite (primrecPred_eqc Primrec.id 1) (Primrec.const 3)
      (Primrec.ite (primrecPred_eqc Primrec.id 2) (Primrec.const 2)
        (Primrec.ite (primrecPred_eqc Primrec.id 3) (Primrec.const 1) (Primrec.const 0))))

theorem primrec_Φ : Primrec Φ := by
  have a := fun i => primrec_natAbs.comp (primrec_app i)
  unfold Φ
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp (primrec_wph.comp (primrec_app 0)) (a 3)) (a 5)) (a 6)) (a 7)) (a 8)

theorem primrec_endP : Primrec endP :=
  Primrec.nat_iterate primrec_Φ Primrec.id (primrec_F'.comp Primrec.snd).to₂

theorem primrec_un : Primrec un := by
  have : Primrec fun n : ℕ => gi n 0 :=
    Primrec.nat_iterate Primrec.id (Primrec.const 0)
      (Primrec.int_add (Primrec.int_mul (Primrec.const 3) Primrec.snd) (Primrec.const 1)).to₂
  exact this.of_eq gi_zero_eq

/-- The inverse of `un` (`unInv (un n) = n`). -/
def unInv (y : ℤ) : ℕ := (List.range (y.toNat + 1)).findIdx fun n => decide (un n = y)

theorem unInv_un (n : ℕ) : unInv (un n) = n := by
  have hex : ∃ x ∈ List.range ((un n).toNat + 1), decide (un x = un n) = true :=
    ⟨n, List.mem_range.2 (by have := le_un n; omega), by simp⟩
  have hlt := List.findIdx_lt_length_of_exists hex
  have hget := List.findIdx_getElem (w := hlt)
  rw [List.getElem_range, decide_eq_true_eq] at hget
  exact un_inj hget

theorem un_unInv_iff (y : ℤ) : un (unInv y) = y ↔ ∃ n, y = un n := by
  constructor
  · intro h; exact ⟨_, h.symm⟩
  · rintro ⟨n, rfl⟩; rw [unInv_un]

theorem primrec_unInv : Primrec unInv := by
  unfold unInv
  exact Primrec.list_findIdx (Primrec.list_range.comp (Primrec.succ.comp primrec_int_toNat))
    (Primrec.eq.comp (primrec_un.comp Primrec.snd) Primrec.fst).decide

theorem primrec_σ : Primrec fun p : ℤ × ℤ × ℤ => σ p.1 p.2.1 p.2.2 := by
  have a := Primrec.fst (α := ℤ) (β := ℤ × ℤ)
  have b := Primrec.fst.comp (Primrec.snd (α := ℤ) (β := ℤ × ℤ))
  have c := Primrec.snd.comp (Primrec.snd (α := ℤ) (β := ℤ × ℤ))
  exact primrec_mk9 (Primrec.const 0) (Primrec.const 0) (Primrec.const 0) a a b b c c

theorem primrec_goal : Primrec goal :=
  primrec_mk9 (Primrec.const 4) (Primrec.const 0) (Primrec.const 0) (Primrec.const 0) primrec_un
    (Primrec.const 0) (Primrec.const 0) (Primrec.const 0) (Primrec.const 0)

/-! ### The one-query reduction -/

/-- The decidable part of `Dk` on the terminal point `z`. -/
def c2 (e : ℕ) (z : Vec 9) : Prop :=
  endP (σ (z 4) (z 6) (z 8)) = z ∧ z 4 = un e ∧ un (unInv (z 6)) = z 6 ∧ un (unInv (z 8)) = z 8

theorem Dk_iff (e : ℕ) (x : Vec 9) :
    Dk e x ↔ endP x = goal e ∨ (c2 e (endP x) ∧ W e (unInv (endP x 6))) := by
  unfold Dk DkE K c2
  set z := endP x
  constructor
  · rintro (h | ⟨h1, h2, ⟨n, hn, hW⟩, h3⟩)
    · exact Or.inl h
    · refine Or.inr ⟨⟨h1, h2, (un_unInv_iff _).2 ⟨n, hn⟩, (un_unInv_iff _).2 h3⟩, ?_⟩
      rw [hn, unInv_un]; exact hW
  · rintro (h | ⟨⟨h1, h2, h3, h4⟩, hW⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2, ⟨_, h3.symm, hW⟩, (un_unInv_iff _).1 h4⟩

theorem primrecPred_c2 (e : ℕ) : PrimrecPred (c2 e) := by
  have c := primrec_app
  unfold c2
  refine PrimrecPred.and (Primrec.eq.comp (primrec_endP.comp (primrec_σ.comp
    (Primrec.pair (c 4) (Primrec.pair (c 6) (c 8))))) Primrec.id) (PrimrecPred.and
    (Primrec.eq.comp (c 4) (Primrec.const _)) (PrimrecPred.and
    (Primrec.eq.comp (primrec_un.comp (primrec_unInv.comp (c 6))) (c 6))
    (Primrec.eq.comp (primrec_un.comp (primrec_unInv.comp (c 8))) (c 8))))

/-- **The goal component is Turing reducible to `W e` (one query).** -/
theorem comp_le_W (e : ℕ) :
    TuringReducible (CEFam.chiP fun x : Vec 9 => Connected rules x (goal e)) (CEFam.chiP (W e)) := by
  classical
  let q : ℕ → ℕ := fun n => (dec9 n).elim 0 fun x => unInv (endP x 6)
  let h : ℕ → ℕ → ℕ := fun n g => (dec9 n).elim 0 fun x =>
    if endP x = goal e then 1 else if c2 e (endP x) ∧ g = 1 then 1 else 0
  have hq : Computable q := by
    refine (Primrec.option_casesOn Primrec.decode (Primrec.const 0)
      (primrec_unInv.comp ((primrec_app 6).comp (primrec_endP.comp Primrec.snd))).to₂).to_comp.of_eq ?_
    intro n
    simp only [q]
    cases dec9 n <;> rfl
  have hh : Computable₂ h := by
    have hc2 := (primrecPred_c2 e).comp (primrec_endP.comp (Primrec.snd (α := ℕ × ℕ) (β := Vec 9)))
    refine (Primrec.option_casesOn (Primrec.decode.comp Primrec.fst) (Primrec.const 0)
      (Primrec.ite (Primrec.eq.comp (primrec_endP.comp Primrec.snd) (Primrec.const (goal e)))
        (Primrec.const 1) (Primrec.ite (hc2.and (Primrec.eq.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.const 1))) (Primrec.const 1) (Primrec.const 0))).to₂).to_comp.of_eq ?_
    intro p
    simp only [h]
    cases dec9 p.1 <;> rfl
  have key : ∀ o : Option (Vec 9), (o.elim 0 fun a => if Connected rules a (goal e) then 1 else 0) =
      o.elim 0 fun x => if endP x = goal e then 1 else
        if c2 e (endP x) ∧ (if W e (o.elim 0 fun x => unInv (endP x 6)) then 1 else 0) = 1 then 1 else 0 := by
    intro o
    cases o with
    | none => rfl
    | some x =>
      simp only [Option.elim_some, connected_iff, Dk_iff]
      by_cases h1 : endP x = goal e
      · simp [h1]
      · by_cases hW : W e (unInv (endP x 6))
        · simp [h1, hW]
        · simp [h1, hW]
  refine CEFam.reducible_one_query hq hh fun n => ?_
  rw [CEFam.chi_nat]
  exact key _

/-- **`W e` is many-one (hence Turing) reducible to the goal component.** -/
theorem W_le_comp (e : ℕ) :
    TuringReducible (CEFam.chiP (W e)) (CEFam.chiP fun x : Vec 9 => Connected rules x (goal e)) := by
  classical
  refine CEFam.reducible_one_query (q := fun n => enc9 (σ (un e) (un n) 0)) (h := fun _ g => g)
    ?_ Computable.snd ?_
  · exact (Primrec.encode.comp (primrec_σ.comp (Primrec.pair (Primrec.const (un e))
      (Primrec.pair primrec_un (Primrec.const 0))))).to_comp
  · intro n
    rw [CEFam.chi_nat, CEFam.chi_encode, ← W_iff_connected]

end BooneDeg
