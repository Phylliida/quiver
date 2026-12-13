import QuiverMutation.IceComp.Main

/-!
# `R ↦ B_P` is primitive recursive (for each number `k` of generators)

`BPf R t₁ t₂` is `B_P` with natural indices (`0` outside `[0, 8m]`). **`primrec_mP`** and **`primrec_BPf`**: the
size `m_P` and the flattened matrix are primitive recursive functions of the relator list `R`.

Route: the normals' matrices `gl R = 1 :: Tm R` (`Tm` = letters, `R_J` with `wmat(ι(r)) = M_r` a left fold, and
`q·r`), the Gram entries `Aat`, the data `xn`, `V` as a double list sum, and a natural-number version `baseN` of the
base matrix (`t ↦ (t / 8, t % 8)`, `t = 8m` the frozen index; `M_ij(a,b) = (M4)₊ / 4` since `M4 > 0`).
-/

namespace IceComp

open Matrix Tang QuiverMutation

variable {k : ℕ}

/-! ### Primitive recursive helpers -/

section Help

variable {α : Type*} [Primcodable α]

lemma pr_lsum {f : α → List ℤ} (hf : Primrec f) : Primrec fun a => (f a).sum :=
  (Primrec.list_foldl (h := fun (_ : α) (p : ℤ × ℤ) => p.1 + p.2) hf (Primrec.const 0)
    (primrec_int_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun a => by rw [List.sum_eq_foldl]

lemma pr_abs {f : α → ℤ} (hf : Primrec f) : Primrec fun a => |f a| :=
  (hf.int_pos.int_add hf.int_neg.int_pos).of_eq fun a => by
    simp only [QuiverMutation.pos]
    rcases le_total 0 (f a) with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring

lemma pr_bil {X Y : α → Mat 2} (hX : Primrec X) (hY : Primrec Y) :
    Primrec fun a => Tang.bil (vec2 (X a)) (vec2 (Y a)) :=
  ((((pr_ent hX 0 0).int_mul (pr_ent hY 1 1)).int_sub ((pr_ent hX 0 1).int_mul (pr_ent hY 1 0))).int_sub
    ((pr_ent hX 1 0).int_mul (pr_ent hY 0 1))).int_add ((pr_ent hX 1 1).int_mul (pr_ent hY 0 0))

end Help

lemma sum_range_list (n : ℕ) (f : ℕ → ℤ) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-! ### The normals -/

variable (R : List (WordProblem.Word k))

/-- The matrices of the normals `g_0 = 1, g_l = φ(T_l)`. -/
def gl : List (Mat 2) := ([] :: TL R).map (Rk k).wmat

lemma length_gl : (gl R).length = mP R := by simp [gl, mP]

lemma nv_eq (i : Fin (mP R)) : nv R i = vec2 ((gl R).getD i 0) := by
  have hi : (i : ℕ) < (gl R).length := by rw [length_gl]; exact i.2
  rw [List.getD_eq_getElem _ _ hi]
  show vec2 ((Rk k).wmat (([] :: TL R).get i)) = vec2 ((gl R)[(i : ℕ)])
  simp only [gl, List.getElem_map, List.get_eq_getElem]

/-- The fixed part of `R_J` (squares and commutators). -/
def RJfix (k : ℕ) : List (LW k) :=
  (allL k).map (fun q => [(q, true), (q, true)]) ++
    ((List.finRange (k + 2)).flatMap fun ω => (allD k).map fun d => commA (dw (Sum.inl ω)) (dw d))

/-- The matrices of `R_J`. -/
def RJm : List (Mat 2) := (RJfix k).map (Rk k).wmat ++ R.map Mu

lemma RJm_eq : (RJ R).map (Rk k).wmat = RJm R := by
  simp only [RJ, RJfix, RJm, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro r _
  exact (Mu_eq r).symm

/-- The matrices of `T`. -/
def Tm : List (Mat 2) :=
  (allL k).map (fun q => gmat (lidx q)) ++ RJm R ++ (allL k).flatMap fun q => (RJm R).map fun M => gmat (lidx q) * M

lemma wmat_single (q : Ltr k) (r : LW k) : (Rk k).wmat ((q, true) :: r) = gmat (lidx q) * (Rk k).wmat r := by
  simp [RepJ.wmat, RepJ.wletter, Rk, prep]

lemma gl_eq : gl R = 1 :: Tm R := by
  simp only [gl, TL, Tm, List.map_cons, List.map_append, List.map_map, List.map_flatMap]
  refine congrArg _ (congrArg₂ _ (congrArg₂ _ ?_ (RJm_eq R)) ?_)
  · apply List.map_congr_left; intro q _
    rw [Function.comp_apply, wmat_single]; simp [RepJ.wmat]
  · apply List.flatMap_congr; intro q _
    rw [← RJm_eq, List.map_map]
    apply List.map_congr_left; intro r _
    rw [Function.comp_apply, Function.comp_apply, wmat_single]

lemma primrec_RJm : Primrec (RJm (k := k)) :=
  Primrec.list_append.comp (Primrec.const _) (Primrec.list_map Primrec.id ((primrec_Mu (k := k)).comp
    Primrec.snd).to₂)

lemma primrec_flat (l : List (Ltr k)) :
    Primrec fun R : List (WordProblem.Word k) => l.flatMap fun q => (RJm R).map fun M => gmat (lidx q) * M := by
  induction l with
  | nil => exact Primrec.const []
  | cons q l ih =>
    exact (Primrec.list_append.comp (Primrec.list_map primrec_RJm
      (pr_mul (Primrec.const (gmat (lidx q) : Mat 2)) Primrec.snd).to₂) ih).of_eq fun R => by
        simp [List.flatMap_cons]

lemma primrec_gl : Primrec (gl (k := k)) :=
  (Primrec.list_cons.comp (Primrec.const (1 : Mat 2)) (Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.const _) primrec_RJm) (primrec_flat (allL k)))).of_eq
    fun R => (gl_eq R).symm

/-- **The size `m_P` is primitive recursive in `R`.** -/
theorem primrec_mP : Primrec (mP (k := k)) :=
  (Primrec.list_length.comp primrec_gl).of_eq fun R => length_gl R

/-! ### Gram entries, scale, data -/

/-- `A_ij` with natural indices. -/
def Aat (i j : ℕ) : ℤ := Tang.bil (vec2 ((gl R).getD i 0)) (vec2 ((gl R).getD j 0))

/-- `x⁰_j` with natural index. -/
def xn (j : ℕ) : ℤ := Tang.bil (vec2 Xm) (vec2 ((gl R).getD j 0))

lemma AP_eq (i j : Fin (mP R)) : AP R i j = Aat R i j := by rw [AP, nv_eq, nv_eq]; rfl

lemma xP_eq (j : Fin (mP R)) : xP R j = xn R j := by rw [xP, evP, nv_eq]; rfl

lemma VP_eq : VP R = ((List.range (mP R)).map fun i => ((List.range (mP R)).map fun j => |Aat R i j|).sum).sum := by
  rw [sum_range_list, VP]
  simp only [AP_eq]
  rw [← Fin.sum_univ_eq_sum_range (fun i => ((List.range (mP R)).map fun j => |Aat R i j|).sum)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_range_list, ← Fin.sum_univ_eq_sum_range (fun j => |Aat R i j|)]

section Prim

variable {α : Type*} [Primcodable α]

lemma pr_gl_get {f : α → List (WordProblem.Word k)} {g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => (gl (f a)).getD (g a) 0 :=
  (Primrec.list_getD (0 : Mat 2)).comp (primrec_gl.comp hf) hg

lemma pr_Aat {f : α → List (WordProblem.Word k)} {g h : α → ℕ} (hf : Primrec f) (hg : Primrec g)
    (hh : Primrec h) : Primrec fun a => Aat (f a) (g a) (h a) :=
  pr_bil (pr_gl_get hf hg) (pr_gl_get hf hh)

lemma pr_xn {f : α → List (WordProblem.Word k)} {g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => xn (f a) (g a) :=
  pr_bil (Primrec.const (Xm : Mat 2)) (pr_gl_get hf hg)

end Prim

lemma primrec_VP : Primrec (VP (k := k)) := by
  have hm := primrec_mP (k := k)
  have hin : Primrec₂ fun (R : List (WordProblem.Word k)) (i : ℕ) =>
      ((List.range (mP R)).map fun j => |Aat R i j|).sum := by
    refine pr_lsum (Primrec.list_map (Primrec.list_range.comp (hm.comp Primrec.fst)) ?_)
    exact (pr_abs (pr_Aat (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂
  exact (pr_lsum (Primrec.list_map (Primrec.list_range.comp hm) hin)).of_eq fun R => (VP_eq R).symm

lemma primrec_LP : Primrec (LP (k := k)) :=
  ((Primrec.const (2 * 10 ^ 18 : ℤ)).int_mul (primrec_VP.int_add (Primrec.const 1))).of_eq fun _ => rfl

/-! ### Entries with natural indices -/

/-- `ε`, `u`, `h` with natural index (`0` from `8` on). -/
def epsn (a : ℕ) : ℤ := [1, 1, 1, 1, -1, -1, -1, -1].getD a 0
def uun (a : ℕ) : ℤ := [1, 1, -1, -1, 1, 1, -1, -1].getD a 0
def hhn (a : ℕ) : ℤ := [1017, 985, 1003, 999, 1009, 993, 1015, 987].getD a 0

lemma epsn_val (a : Fin 8) : epsn a.val = eps a := by fin_cases a <;> rfl
lemma uun_val (a : Fin 8) : uun a.val = uu a := by fin_cases a <;> rfl
lemma hhn_val (a : Fin 8) : hhn a.val = hh a := by fin_cases a <;> rfl

/-- `M_ij(a,b) = (M4)₊ / 4` with natural indices. -/
def Mvn (L c : ℤ) (a b : ℕ) : ℤ := (((4 * L + 2) * hhn a * hhn b - c * uun a * uun b).toNat / 4 : ℕ)

lemma Mv_eq (L c : ℤ) (a b : Fin 8) (h : 0 < M4 L c a b) : Mv L c a b = Mvn L c a.val b.val := by
  have e : (4 * L + 2) * hhn a.val * hhn b.val - c * uun a.val * uun b.val = M4 L c a b := by
    rw [hhn_val, hhn_val, uun_val, uun_val]; rfl
  rw [Mvn, e, Mv]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, M4 L c a b = n := ⟨_, (Int.toNat_of_nonneg h.le).symm⟩
  rw [hn, Int.toNat_natCast]
  omega

/-- The base matrix with natural indices (`t = 8m` is the frozen index, `t ↦ (t / 8, t % 8)` otherwise). -/
def baseN (A : ℕ → ℕ → ℤ) (L : ℤ) (x : ℕ → ℤ) (m t1 t2 : ℕ) : ℤ :=
  if t1 = 8 * m then (if t2 = 8 * m then 0 else x (t2 / 8) * uun (t2 % 8))
  else if t2 = 8 * m then -(x (t1 / 8) * uun (t1 % 8))
  else if t1 / 8 = t2 / 8 then 0
  else (if t1 / 8 < t2 / 8 then 1 else -1) * epsn (t1 % 8) * epsn (t2 % 8) *
    Mvn L (A (t1 / 8) (t2 / 8)) (t1 % 8) (t2 % 8)

/-- **`B_P` with natural indices** (`0` outside `[0, 8 m_P]`). -/
def BPf (t1 t2 : ℕ) : ℤ :=
  if h : t1 < 8 * mP R + 1 ∧ t2 < 8 * mP R + 1 then BP R ⟨t1, h.1⟩ ⟨t2, h.2⟩ else 0

lemma eqv_symm_lt (m t : ℕ) (ht : t < 8 * m) :
    (eqv m).symm ⟨t, by omega⟩ = some (⟨t / 8, by omega⟩, ⟨t % 8, by omega⟩) := by
  rw [Equiv.symm_apply_eq]
  simp only [eqv, Equiv.trans_apply, Equiv.optionCongr_apply, Option.map_some, finProdFinEquiv,
    Equiv.coe_fn_mk, finCongr_apply]
  ext
  simp only [finSuccEquivLast_symm_some, Fin.val_castSucc, Fin.val_cast]
  omega

lemma eqv_symm_eq (m t : ℕ) (ht : t < 8 * m + 1) (h : 8 * m ≤ t) : (eqv m).symm ⟨t, ht⟩ = none := by
  rw [show (⟨t, ht⟩ : Fin (8 * m + 1)) = Fin.last (8 * m) from Fin.ext (by simp; omega), ← eqv_none,
    Equiv.symm_apply_apply]

lemma BP_eq (t1 t2 : ℕ) (h1 : t1 < 8 * mP R + 1) (h2 : t2 < 8 * mP R + 1) :
    BP R ⟨t1, h1⟩ ⟨t2, h2⟩ = baseN (Aat R) (LP R) (xn R) (mP R) t1 t2 := by
  simp only [BP, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases Nat.lt_or_ge t1 (8 * mP R) with c1 | c1 <;> rcases Nat.lt_or_ge t2 (8 * mP R) with c2 | c2
  · rw [eqv_symm_lt _ _ c1, eqv_symm_lt _ _ c2]
    simp only [BI, baseM, baseN, if_neg (show t1 ≠ 8 * mP R by omega), if_neg (show t2 ≠ 8 * mP R by omega)]
    by_cases hb : t1 / 8 = t2 / 8
    · rw [if_pos (Fin.ext hb), if_pos hb]
    · have hij : (⟨t1 / 8, by omega⟩ : Fin (mP R)) ≠ ⟨t2 / 8, by omega⟩ := fun e => hb (congrArg Fin.val e)
      rw [if_neg hij, if_neg hb, Mv_eq _ _ _ _ ((pairHyp R).pos _ _ hij _ _), AP_eq, ← epsn_val, ← epsn_val]
      congr 3
      simp only [oP, Fin.mk_lt_mk]
      rcases Nat.lt_or_gt_of_ne hb with h | h
      · simp [h]
      · simp [h, Nat.not_lt.2 h.le]
  · rw [eqv_symm_lt _ _ c1, eqv_symm_eq _ _ h2 c2]
    simp only [BI, baseM, baseN, if_neg (show t1 ≠ 8 * mP R by omega), if_pos (show t2 = 8 * mP R by omega),
      xP_eq, ← uun_val]
  · rw [eqv_symm_eq _ _ h1 c1, eqv_symm_lt _ _ c2]
    simp only [BI, baseM, baseN, if_pos (show t1 = 8 * mP R by omega), if_neg (show t2 ≠ 8 * mP R by omega),
      xP_eq, ← uun_val]
  · rw [eqv_symm_eq _ _ h1 c1, eqv_symm_eq _ _ h2 c2]
    simp only [BI, baseM, baseN, if_pos (show t1 = 8 * mP R by omega), if_pos (show t2 = 8 * mP R by omega)]

section Prim

variable {α : Type*} [Primcodable α]

lemma pr_tab (l : List ℤ) {g : α → ℕ} (hg : Primrec g) : Primrec fun a => l.getD (g a) 0 :=
  (Primrec.list_getD 0).comp (Primrec.const l) hg

lemma pr_Mvn {L c : α → ℤ} {g h : α → ℕ} (hL : Primrec L) (hc : Primrec c) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => Mvn (L a) (c a) (g a) (h a) := by
  have hM : Primrec fun a => (4 * L a + 2) * hhn (g a) * hhn (h a) - c a * uun (g a) * uun (h a) :=
    ((((Primrec.const 4).int_mul hL).int_add (Primrec.const 2)).int_mul (pr_tab _ hg)).int_mul (pr_tab _ hh)
      |>.int_sub ((hc.int_mul (pr_tab _ hg)).int_mul (pr_tab _ hh))
  exact primrec_int_ofNat.comp (Primrec.nat_div.comp (primrec_int_toNat.comp hM) (Primrec.const 4))

end Prim

/-- **`R ↦ B_P` is primitive recursive** (flattened: `(R, t₁, t₂) ↦ (B_P)_{t₁ t₂}`, `0` outside). -/
theorem primrec_BPf : Primrec fun p : List (WordProblem.Word k) × ℕ × ℕ => BPf p.1 p.2.1 p.2.2 := by
  have hR : Primrec fun p : List (WordProblem.Word k) × ℕ × ℕ => p.1 := Primrec.fst
  have h1 : Primrec fun p : List (WordProblem.Word k) × ℕ × ℕ => p.2.1 := Primrec.fst.comp Primrec.snd
  have h2 : Primrec fun p : List (WordProblem.Word k) × ℕ × ℕ => p.2.2 := Primrec.snd.comp Primrec.snd
  have h8m := Primrec.nat_mul.comp (Primrec.const 8) (primrec_mP.comp hR)
  have hN := Primrec.nat_add.comp h8m (Primrec.const 1)
  have d1 := Primrec.nat_div.comp h1 (Primrec.const 8)
  have d2 := Primrec.nat_div.comp h2 (Primrec.const 8)
  have r1 := Primrec.nat_mod.comp h1 (Primrec.const 8)
  have r2 := Primrec.nat_mod.comp h2 (Primrec.const 8)
  have hE : Primrec fun p : List (WordProblem.Word k) × ℕ × ℕ =>
      baseN (Aat p.1) (LP p.1) (xn p.1) (mP p.1) p.2.1 p.2.2 :=
    (Primrec.ite (Primrec.eq.comp h1 h8m)
      (Primrec.ite (Primrec.eq.comp h2 h8m) (Primrec.const 0) ((pr_xn hR d2).int_mul (pr_tab _ r2)))
      (Primrec.ite (Primrec.eq.comp h2 h8m) ((pr_xn hR d1).int_mul (pr_tab _ r1)).int_neg
        (Primrec.ite (Primrec.eq.comp d1 d2) (Primrec.const 0)
          ((((Primrec.ite (Primrec.nat_lt.comp d1 d2) (Primrec.const 1) (Primrec.const (-1))).int_mul
            (pr_tab _ r1)).int_mul (pr_tab _ r2)).int_mul
            (pr_Mvn (primrec_LP.comp hR) (pr_Aat hR d1 d2) r1 r2))))).of_eq fun p => rfl
  refine (Primrec.ite (PrimrecPred.and (Primrec.nat_lt.comp h1 hN) (Primrec.nat_lt.comp h2 hN)) hE
    (Primrec.const 0)).of_eq fun p => ?_
  rw [BPf]
  split_ifs with h
  · exact (BP_eq p.1 _ _ h.1 h.2).symm
  · rfl

/-- **Theorem A, lower bound, bundled** (`ICEC-PROOF.md` §0, §9): for each `k`, the construction `R ↦ (m_P, B_P)` is
primitive recursive, every `B_P` is a skew-symmetric `(8 m_P + 1)`-square integer matrix, and the word problem of
`P = (k, R)` Turing-reduces to the labelled ice orbit of `B_P` with the last index frozen (arbitrary targets). -/
theorem theoremA_lower (k : ℕ) :
    Primrec (mP (k := k)) ∧ Primrec (fun p : List (WordProblem.Word k) × ℕ × ℕ => BPf p.1 p.2.1 p.2.2) ∧
      ∀ R : List (WordProblem.Word k), IsSkew (BP R) ∧
        TuringReducible (CEFam.chiP (WordProblem.IsTrivial R))
          (CEFam.chiP (IceSlice.IceReach (Fin.last (8 * mP R)) (BP R))) :=
  ⟨primrec_mP, primrec_BPf, fun R => ⟨isSkew_BP R, wp_le_iceReach k R⟩⟩

end IceComp
