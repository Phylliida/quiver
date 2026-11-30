import QuiverMutation.Tang.Core

/-!
# Restoring the frozen–frozen entries (Track Q, milestone Q4)

Tang, *Undecidability of quiver mutation equivalence* (arXiv 2611.00158v2), §6.
See `docs/tang-undecidability/BLUEPRINT-Q.md`, §2.4.

* `gad6_word`: Tang's 4-vertex gadget word `0, 2, 1, 3` restores the gadget and both frozen rows and
  adds `8` to `b_fg`, **for every value of `b_fg`** (one `decide` computation at `b = 0`,
  `gad6_word0`, plus the shift lemma `gmutate_add_sh`: `b_fg` never enters a correction).
* `gmutateSeq_gadWord`, `gmutateSeq_gadWord_rev`: the same inside `I6`, via locality and the
  embedding `gadEmb : Fin 6 ↪ I6`.
* `ff_mod16`: along main-component words, frozen–frozen entries change by multiples of 16;
  `ff_correct`: gadget words clear the frozen–frozen block.
* `BD`, `KpConn`, `gmutateSeq_kp_row`: block diagonality, connectivity of the main component and
  main-row locality are preserved; hence the endpoint relabelling maps the main component to itself.
* `mutEquivFix_iff_reach5`: equivalence with active letters and frozen indices fixed ⟺ `Reach5`.
-/

namespace Tang

open QuiverMutation Matrix

/-! ### The 6 × 6 gadget computation (for every value of `b_fg`) -/

/-- The gadget block (rows 0–3) with the frozen indices `f = 4`, `g = 5` and `b_fg = b`. -/
def gad6 (b : ℤ) : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 2, 0, -2, -2, 0;
     -2, 0, 2, 0, 2, -2;
     0, -2, 0, 2, -2, 2;
     2, 0, -2, 0, 2, 0;
     2, -2, 2, -2, 0, b;
     0, 2, -2, 0, -b, 0]

/-- Tang's table (§6): the word `0, 2, 1, 3` restores everything and adds `8` to `b_fg`. -/
theorem gad6_word0 : gmutateSeq [0, 2, 1, 3] (gad6 0) = gad6 8 := by decide

/-- Iterated shift lemma (T8). -/
lemma gmutateSeq_add_sh {ι : Type*} [DecidableEq ι] {f g : ι} (ws : List ι)
    (hws : ∀ k ∈ ws, k ≠ f ∧ k ≠ g) (B : Matrix ι ι ℤ) (b : ℤ) :
    gmutateSeq ws (B + b • sh f g) = gmutateSeq ws B + b • sh f g := by
  induction ws generalizing B with
  | nil => rfl
  | cons k ws ih =>
    simp only [gmutateSeq_cons]
    rw [gmutate_add_sh (hws k (by simp)).1 (hws k (by simp)).2,
      ih (fun x hx => hws x (by simp [hx]))]

lemma gad6_add (b c : ℤ) : gad6 (b + c) = gad6 b + c • sh 4 5 := by
  ext i j
  simp only [add_apply, smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [gad6, sh]
  all_goals ring

/-- The gadget identity holds for every value of the frozen–frozen entry. -/
theorem gad6_word (b : ℤ) : gmutateSeq [0, 2, 1, 3] (gad6 b) = gad6 (b + 8) := by
  have h0 : gad6 b = gad6 0 + b • sh 4 5 := by rw [← gad6_add]; simp
  rw [h0, gmutateSeq_add_sh _ (by decide), gad6_word0, add_comm b 8, gad6_add]

/-! ### Locality -/

/-- Mutations at letters `L ⊆ S` whose neighbours lie in `S` only change entries in `S × S`. -/
lemma gmutateSeq_local {ι : Type*} [DecidableEq ι] (S L : Set ι) (hLS : L ⊆ S) :
    ∀ (ws : List ι), (∀ k ∈ ws, k ∈ L) → ∀ (B : Matrix ι ι ℤ),
      (∀ k ∈ L, ∀ z ∉ S, B z k = 0 ∧ B k z = 0) →
      (∀ x y, (x ∉ S ∨ y ∉ S) → gmutateSeq ws B x y = B x y) ∧
      (∀ k ∈ L, ∀ z ∉ S, gmutateSeq ws B z k = 0 ∧ gmutateSeq ws B k z = 0)
  | [], _, B, hsupp => ⟨fun _ _ _ => rfl, hsupp⟩
  | k :: ws, hws, B, hsupp => by
    have hk : k ∈ L := hws k (by simp)
    have hloc : ∀ x y, (x ∉ S ∨ y ∉ S) → gmutate k B x y = B x y :=
      fun x y hxy => gmutate_apply_of_not_mem S (hLS hk) (hsupp k hk) hxy
    have hsupp' : ∀ k' ∈ L, ∀ z ∉ S, gmutate k B z k' = 0 ∧ gmutate k B k' z = 0 := by
      intro k' hk' z hz
      rw [hloc z k' (Or.inl hz), hloc k' z (Or.inr hz)]
      exact hsupp k' hk' z hz
    obtain ⟨h1, h2⟩ := gmutateSeq_local S L hLS ws (fun x hx => hws x (by simp [hx])) _ hsupp'
    refine ⟨fun x y hxy => ?_, h2⟩
    simp only [gmutateSeq_cons]
    rw [h1 x y hxy, hloc x y hxy]

/-- Iterated (T7): mutation at letters of an embedded block commutes with taking the block. -/
lemma gmutateSeq_submatrix {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (e : κ ↪ ι) :
    ∀ (ws : List κ) (B : Matrix ι ι ℤ),
      (gmutateSeq (ws.map e) B).submatrix e e = gmutateSeq ws (B.submatrix e e)
  | [], _ => rfl
  | k :: ws, B => by
    simp only [List.map_cons, gmutateSeq_cons]
    rw [gmutateSeq_submatrix e ws, gmutate_submatrix]

/-! ### Gadgets inside `I6` -/

variable {K R : Type*} [DecidableEq K] [DecidableEq R]

/-- Mutation equivalence with active letters only and a relabelling that fixes every frozen index. -/
def MutEquivFix (B B' : Matrix (I6 K R) (I6 K R) ℤ) : Prop :=
  ∃ (ks : List (Act K R)) (π : Equiv.Perm (Act K R)),
    gmutateSeq (ks.map Sum.inl) B = grelabel (π.sumCongr 1) B'

/-- The row of gadget vertex `g` in every `M6 E d` (independent of `E` and `d`). -/
def gadEntry (g : Gad K R) (y : I6 K R) : ℤ := match y with
  | Sum.inl (Sum.inl _) => 0
  | Sum.inl (Sum.inr g') => if g.1 = g'.1 then gadP g.2 g'.2 else 0
  | Sum.inr h => -gadRow h g

/-- All entries of `B` with an index in gadget `p` are as in `M6`. -/
structure GadPristine (B : Matrix (I6 K R) (I6 K R) ℤ) (p : Fr K R × Fr K R) : Prop where
  row : ∀ i y, B (gd (p, i)) y = gadEntry (p, i) y
  col : ∀ i y, B y (gd (p, i)) = -gadEntry (p, i) y

lemma M6_gd_row (E : Matrix K K ℤ) (d : R → K → ℤ) (g : Gad K R) (y : I6 K R) :
    M6 E d (gd g) y = gadEntry g y := by
  rcases y with (a | g') | h
  · rfl
  · rfl
  · simp [gadEntry]

lemma M6_gd_col (E : Matrix K K ℤ) (d : R → K → ℤ) (g : Gad K R) (y : I6 K R) :
    M6 E d y (gd g) = -gadEntry g y := by
  rcases y with (a | g') | h
  · simp [gadEntry]
  · simp only [M6_gd_gd, gadEntry]
    by_cases hg : g'.1 = g.1
    · rw [if_pos hg, if_pos hg.symm, gadP_skew]
    · rw [if_neg hg, if_neg (Ne.symm hg), neg_zero]
  · simp [gadEntry]

lemma gadPristine_M6 (E : Matrix K K ℤ) (d : R → K → ℤ) (p : Fr K R × Fr K R) :
    GadPristine (M6 E d) p :=
  ⟨fun i y => M6_gd_row E d (p, i) y, fun i y => M6_gd_col E d (p, i) y⟩

lemma sh_gd_left (f g : Fr K R) (q : Gad K R) (y : I6 K R) :
    sh (Sum.inr f : I6 K R) (Sum.inr g) (gd q) y = 0 := by simp [sh]

lemma sh_gd_right (f g : Fr K R) (q : Gad K R) (y : I6 K R) :
    sh (Sum.inr f : I6 K R) (Sum.inr g) y (gd q) = 0 := by simp [sh]

lemma GadPristine.add_sh {B : Matrix (I6 K R) (I6 K R) ℤ} {p : Fr K R × Fr K R}
    (h : GadPristine B p) (f g : Fr K R) (c : ℤ) :
    GadPristine (B + c • sh (Sum.inr f) (Sum.inr g)) p where
  row i y := by simp [sh_gd_left, h.row i y]
  col i y := by simp [sh_gd_right, h.col i y]

lemma GIsSkew.add_sh {ι : Type*} [DecidableEq ι] {B : Matrix ι ι ℤ} (hB : GIsSkew B) {f g : ι}
    (hfg : f ≠ g) (c : ℤ) : GIsSkew (B + c • sh f g) := by
  intro x y
  simp only [add_apply, smul_apply, smul_eq_mul, hB x y, sh]
  by_cases h1 : x = f <;> by_cases h2 : y = g <;> by_cases h3 : x = g <;> by_cases h4 : y = f <;>
    simp_all <;> ring

/-- The embedding of the gadget `(f, g)` and its two frozen indices. -/
def gadFun (f g : Fr K R) : Fin 6 → I6 K R :=
  ![gd ((f, g), 0), gd ((f, g), 1), gd ((f, g), 2), gd ((f, g), 3), Sum.inr f, Sum.inr g]

omit [DecidableEq K] [DecidableEq R] in
lemma gadFun_injective {f g : Fr K R} (hfg : f ≠ g) : Function.Injective (gadFun f g) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [gadFun]

/-- The embedding of the gadget `(f, g)` (needs `f ≠ g`). -/
def gadEmb {f g : Fr K R} (hfg : f ≠ g) : Fin 6 ↪ I6 K R := ⟨gadFun f g, gadFun_injective hfg⟩

/-- Tang's gadget word `0, 2, 1, 3` for the ordered frozen pair `(f, g)`. -/
def gadWord (f g : Fr K R) : List (Gad K R) := [((f, g), 0), ((f, g), 2), ((f, g), 1), ((f, g), 3)]

omit [DecidableEq K] [DecidableEq R] in
lemma gadWord_map {f g : Fr K R} (hfg : f ≠ g) :
    (gadWord f g).map gd = ([0, 2, 1, 3] : List (Fin 6)).map (gadEmb hfg) := by
  simp [gadWord, gadEmb, gadFun]

lemma submatrix_gadEmb {B : Matrix (I6 K R) (I6 K R) ℤ} (hB : GIsSkew B) {f g : Fr K R}
    (hfg : f ≠ g) (hpr : GadPristine B (f, g)) :
    B.submatrix (gadEmb hfg) (gadEmb hfg) = gad6 (B (Sum.inr f) (Sum.inr g)) := by
  have hgf : B (Sum.inr g) (Sum.inr f) = -B (Sum.inr f) (Sum.inr g) := hB _ _
  have hff : B (Sum.inr f) (Sum.inr f) = 0 := hB.diag _
  have hgg : B (Sum.inr g) (Sum.inr g) = 0 := hB.diag _
  have hr := hpr.row
  have hc := hpr.col
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gadEmb, gadFun, gad6, hr, hc, gadEntry, gadRow, gadP, gadQf, gadQg, hfg, Ne.symm hfg,
      hgf, hff, hgg]

lemma sh_submatrix_gadEmb {f g : Fr K R} (hfg : f ≠ g) :
    (sh (Sum.inr f : I6 K R) (Sum.inr g)).submatrix (gadEmb hfg) (gadEmb hfg) = sh 4 5 := by
  have h4 : (Sum.inr f : I6 K R) = gadEmb hfg 4 := rfl
  have h5 : (Sum.inr g : I6 K R) = gadEmb hfg 5 := rfl
  ext i j
  rw [h4, h5]
  simp only [submatrix_apply, sh, (gadEmb hfg).injective.eq_iff]

omit [DecidableEq K] [DecidableEq R] in
lemma mem_range_gadEmb {f g : Fr K R} (hfg : f ≠ g) (i : Fin 4) :
    (gd ((f, g), i) : I6 K R) ∈ Set.range (gadEmb hfg) := by
  fin_cases i
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩

lemma gadPristine_support {B : Matrix (I6 K R) (I6 K R) ℤ} {f g : Fr K R} (hfg : f ≠ g)
    (hpr : GadPristine B (f, g)) :
    ∀ k ∈ {x : I6 K R | ∃ i : Fin 4, x = gd ((f, g), i)}, ∀ z ∉ Set.range (gadEmb hfg),
      B z k = 0 ∧ B k z = 0 := by
  rintro _ ⟨i, rfl⟩ z hz
  have hE : gadEntry ((f, g), i) z = 0 := by
    rcases z with (a | ⟨q, i'⟩) | h
    · rfl
    · simp only [gadEntry]
      rw [if_neg]
      rintro rfl
      exact hz (mem_range_gadEmb hfg i')
    · simp only [gadEntry, gadRow, neg_eq_zero]
      have hhf : h ≠ f := by rintro rfl; exact hz ⟨4, rfl⟩
      have hhg : h ≠ g := by rintro rfl; exact hz ⟨5, rfl⟩
      simp [hhf, hhg]
  rw [hpr.row, hpr.col, hE, neg_zero]
  exact ⟨rfl, rfl⟩

/-- The gadget word for the pair `(f, g)` adds `8` to `b_fg` (and `−8` to `b_gf`) and fixes every
other entry, for every value of `b_fg`. -/
theorem gmutateSeq_gadWord {B : Matrix (I6 K R) (I6 K R) ℤ} (hB : GIsSkew B) {f g : Fr K R}
    (hfg : f ≠ g) (hpr : GadPristine B (f, g)) :
    gmutateSeq ((gadWord f g).map gd) B = B + (8 : ℤ) • sh (Sum.inr f) (Sum.inr g) := by
  have hLS : {x : I6 K R | ∃ i : Fin 4, x = gd ((f, g), i)} ⊆ Set.range (gadEmb hfg) := by
    rintro _ ⟨i, rfl⟩; exact mem_range_gadEmb hfg i
  have hws : ∀ k ∈ (gadWord f g).map gd, k ∈ {x : I6 K R | ∃ i : Fin 4, x = gd ((f, g), i)} := by
    intro k hk
    simp only [gadWord, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  obtain ⟨hloc, -⟩ := gmutateSeq_local _ _ hLS _ hws B (gadPristine_support hfg hpr)
  ext x y
  by_cases hxy : x ∈ Set.range (gadEmb hfg) ∧ y ∈ Set.range (gadEmb hfg)
  · obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := hxy
    have h1 := congrFun (congrFun (gmutateSeq_submatrix (gadEmb hfg) [0, 2, 1, 3] B) i) j
    rw [← gadWord_map hfg] at h1
    simp only [submatrix_apply] at h1
    rw [h1, submatrix_gadEmb hB hfg hpr, gad6_word, gad6_add]
    have h2 := congrFun (congrFun (sh_submatrix_gadEmb (K := K) (R := R) hfg) i) j
    simp only [submatrix_apply] at h2
    have h3 := congrFun (congrFun (submatrix_gadEmb hB hfg hpr) i) j
    simp only [submatrix_apply] at h3
    simp only [add_apply, smul_apply, smul_eq_mul, h2, h3]
  · have hxy' : x ∉ Set.range (gadEmb hfg) ∨ y ∉ Set.range (gadEmb hfg) := by tauto
    rw [hloc x y hxy']
    have hsh : sh (Sum.inr f : I6 K R) (Sum.inr g) x y = 0 := by
      simp only [sh]
      have hf : (Sum.inr f : I6 K R) ∈ Set.range (gadEmb hfg) := ⟨4, rfl⟩
      have hg : (Sum.inr g : I6 K R) ∈ Set.range (gadEmb hfg) := ⟨5, rfl⟩
      split_ifs with h1 h2
      · exact absurd ⟨h1.1 ▸ hf, h1.2 ▸ hg⟩ hxy
      · exact absurd ⟨h2.1 ▸ hg, h2.2 ▸ hf⟩ hxy
      · rfl
    simp [hsh]

/-- The inverse gadget word subtracts `8` from `b_fg`. -/
theorem gmutateSeq_gadWord_rev {B : Matrix (I6 K R) (I6 K R) ℤ} (hB : GIsSkew B) {f g : Fr K R}
    (hfg : f ≠ g) (hpr : GadPristine B (f, g)) :
    gmutateSeq ((gadWord f g).reverse.map gd) B = B - (8 : ℤ) • sh (Sum.inr f) (Sum.inr g) := by
  have hne : (Sum.inr f : I6 K R) ≠ Sum.inr g := by simpa using hfg
  have hB' : GIsSkew (B + (-8 : ℤ) • sh (Sum.inr f) (Sum.inr g)) := hB.add_sh hne (-8)
  have hpr' := hpr.add_sh f g (-8)
  have key := gmutateSeq_gadWord hB' hfg hpr'
  have e1 : B + (-8 : ℤ) • sh (Sum.inr f : I6 K R) (Sum.inr g) + (8 : ℤ) • sh (Sum.inr f) (Sum.inr g)
      = B := by
    ext x y; simp only [add_apply, smul_apply, smul_eq_mul]; ring
  rw [e1] at key
  have h2 : gmutateSeq ((gadWord f g).map gd).reverse B =
      B + (-8 : ℤ) • sh (Sum.inr f : I6 K R) (Sum.inr g) := by
    conv_lhs => rw [← key]
    exact gmutateSeq_reverse _ _
  rw [List.map_reverse, h2]
  ext x y; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]; ring


/-! ### Frozen–frozen changes along main-component words are multiples of 16 -/

lemma dvd_pos_of_dvd {a x : ℤ} (h : a ∣ x) : a ∣ pos x := by
  rcases le_total 0 x with hx | hx
  · rw [pos_of_nonneg hx]; exact h
  · rw [pos_of_nonpos hx]; exact dvd_zero a

lemma dvd_corr_right (x y : ℤ) : y ∣ corr x y := by
  rw [corr_eq]
  exact dvd_add (dvd_mul_left y _) (Dvd.dvd.mul_left (dvd_pos_of_dvd (dvd_neg.2 dvd_rfl)) x)

lemma sixteen_dvd_corr {x y : ℤ} (hx : 4 ∣ x) (hy : 4 ∣ y) : 16 ∣ corr x y := by
  unfold corr
  have h1 : (16 : ℤ) = 4 * 4 := by norm_num
  rw [h1]
  exact dvd_sub (mul_dvd_mul (dvd_pos_of_dvd hx) (dvd_pos_of_dvd hy))
    (mul_dvd_mul (dvd_pos_of_dvd (dvd_neg.2 hx)) (dvd_pos_of_dvd (dvd_neg.2 hy)))

/-- Frozen–main entries are multiples of 4 and frozen–frozen entries multiples of 16. -/
structure Div4 (B : Matrix (I6 K R) (I6 K R) ℤ) : Prop where
  fk : ∀ h a, 4 ∣ B (Sum.inr h) (kp a)
  kf : ∀ a h, 4 ∣ B (kp a) (Sum.inr h)
  ff : ∀ h h', 16 ∣ B (Sum.inr h) (Sum.inr h')

lemma Div4.gmutate {B : Matrix (I6 K R) (I6 K R) ℤ} (hB : Div4 B) (c : Kp K) :
    Div4 (gmutate (kp c) B) where
  fk h a := by
    rw [gmutate_apply]
    by_cases hc : (Sum.inr h : I6 K R) = kp c ∨ (kp a : I6 K R) = kp c
    · rw [if_pos hc]; exact dvd_neg.2 (hB.fk h a)
    · rw [if_neg hc]; exact dvd_add (hB.fk h a) (dvd_trans (hB.fk h c) (dvd_corr _ _))
  kf a h := by
    rw [gmutate_apply]
    by_cases hc : (kp a : I6 K R) = kp c ∨ (Sum.inr h : I6 K R) = kp c
    · rw [if_pos hc]; exact dvd_neg.2 (hB.kf a h)
    · rw [if_neg hc]; exact dvd_add (hB.kf a h) (dvd_trans (hB.kf c h) (dvd_corr_right _ _))
  ff h h' := by
    rw [gmutate_apply]
    by_cases hc : (Sum.inr h : I6 K R) = kp c ∨ (Sum.inr h' : I6 K R) = kp c
    · rw [if_pos hc]; exact dvd_neg.2 (hB.ff h h')
    · rw [if_neg hc]; exact dvd_add (hB.ff h h') (sixteen_dvd_corr (hB.fk h c) (hB.kf c h'))

lemma div4_M6 (E : Matrix K K ℤ) (X : R → K → ℤ) : Div4 (M6 E X) where
  fk h a := by
    rcases h with s | c
    · simp only [M6_mk_kp, mkRow]; split_ifs
      · exact dvd_mul_right 4 _
      · exact dvd_zero 4
    · simp only [M6_dr_kp]; exact dvd_mul_right 4 _
  kf a h := by
    rcases h with s | c
    · simp only [M6_kp_mk, mkRow]; split_ifs
      · exact dvd_neg.2 (dvd_mul_right 4 _)
      · simp
    · simp only [M6_kp_dr]; exact dvd_neg.2 (dvd_mul_right 4 _)
  ff h h' := by simp

lemma Div4.gmutateSeq {B : Matrix (I6 K R) (I6 K R) ℤ} (hB : Div4 B) :
    ∀ ks : List (Kp K), Div4 (gmutateSeq (ks.map (kp (R := R))) B)
  | [] => hB
  | c :: ks => by
    simp only [List.map_cons, gmutateSeq_cons]
    exact (hB.gmutate c).gmutateSeq ks

/-- Every change of a frozen–frozen entry during a main-component word is divisible by 16. -/
theorem ff_mod16 (E : Matrix K K ℤ) (X : R → K → ℤ) (ks : List (Kp K)) (f g : Fr K R) :
    16 ∣ gmutateSeq (ks.map (kp (R := R))) (M6 E X) (Sum.inr f) (Sum.inr g) :=
  ((div4_M6 E X).gmutateSeq ks).ff f g

/-! ### Cancelling the frozen–frozen block with gadget words -/

/-- Replace the frozen–frozen block by `0`. -/
def zeroFF (B : Matrix (I6 K R) (I6 K R) ℤ) : Matrix (I6 K R) (I6 K R) ℤ := fun x y =>
  match x, y with
  | Sum.inr _, Sum.inr _ => 0
  | x, y => B x y

omit [DecidableEq K] [DecidableEq R] in
@[simp] lemma zeroFF_inl (B : Matrix (I6 K R) (I6 K R) ℤ) (x : Act K R) (y : I6 K R) :
    zeroFF B (Sum.inl x) y = B (Sum.inl x) y := by cases y <;> rfl

omit [DecidableEq K] [DecidableEq R] in
@[simp] lemma zeroFF_inr_inl (B : Matrix (I6 K R) (I6 K R) ℤ) (h : Fr K R) (y : Act K R) :
    zeroFF B (Sum.inr h) (Sum.inl y) = B (Sum.inr h) (Sum.inl y) := rfl

omit [DecidableEq K] [DecidableEq R] in
@[simp] lemma zeroFF_inr_inr (B : Matrix (I6 K R) (I6 K R) ℤ) (h h' : Fr K R) :
    zeroFF B (Sum.inr h) (Sum.inr h') = 0 := rfl

lemma zeroFF_add_sh (B : Matrix (I6 K R) (I6 K R) ℤ) (f g : Fr K R) (c : ℤ) :
    zeroFF (B + c • sh (Sum.inr f) (Sum.inr g)) = zeroFF B := by
  ext x y
  rcases x with x | h <;> rcases y with y | h' <;> simp [sh]

section Mass

variable [Fintype K] [Fintype R]

/-- The total absolute frozen–frozen mass. -/
def ffMass (B : Matrix (I6 K R) (I6 K R) ℤ) : ℕ :=
  ∑ p : Fr K R × Fr K R, (B (Sum.inr p.1) (Sum.inr p.2)).natAbs

lemma ffMass_add_sh_lt {B : Matrix (I6 K R) (I6 K R) ℤ} (hB : GIsSkew B) {f g : Fr K R}
    (hfg : f ≠ g) {c : ℤ} (h8 : 8 ∣ B (Sum.inr f) (Sum.inr g))
    (hc : (B (Sum.inr f) (Sum.inr g) < 0 ∧ c = 8) ∨ (0 < B (Sum.inr f) (Sum.inr g) ∧ c = -8)) :
    ffMass (B + c • sh (Sum.inr f) (Sum.inr g)) < ffMass B := by
  have hgf : B (Sum.inr g) (Sum.inr f) = -B (Sum.inr f) (Sum.inr g) := hB _ _
  apply Finset.sum_lt_sum
  · rintro ⟨p1, p2⟩ _
    simp only [add_apply, smul_apply, smul_eq_mul, sh, Sum.inr.injEq]
    by_cases h1 : p1 = f ∧ p2 = g
    · obtain ⟨rfl, rfl⟩ := h1; simp only [and_self, if_true]; omega
    · by_cases h2 : p1 = g ∧ p2 = f
      · obtain ⟨rfl, rfl⟩ := h2
        simp only [and_self, if_true, if_neg h1, hgf]; omega
      · simp [h1, h2]
  · refine ⟨(f, g), Finset.mem_univ _, ?_⟩
    simp only [add_apply, smul_apply, smul_eq_mul, sh, and_self, if_true]
    omega

/-- The frozen–frozen block can be cleared by gadget words, provided all gadgets are pristine and
all frozen–frozen entries are multiples of 8. -/
theorem ff_correct {B : Matrix (I6 K R) (I6 K R) ℤ} (hB : GIsSkew B)
    (hpr : ∀ p, GadPristine B p) (h8 : ∀ f g, 8 ∣ B (Sum.inr f) (Sum.inr g)) :
    ∃ W : List (Gad K R), gmutateSeq (W.map gd) B = zeroFF B := by
  induction hn : ffMass B using Nat.strong_induction_on generalizing B with
  | _ n ih =>
  by_cases hz : ∀ f g, B (Sum.inr f) (Sum.inr g) = 0
  · refine ⟨[], ?_⟩
    ext x y
    rcases x with x | h <;> rcases y with y | h' <;> simp [hz]
  · obtain ⟨f, hf⟩ := not_forall.1 hz
    obtain ⟨g, hfg0⟩ := not_forall.1 hf
    have hfg : f ≠ g := by rintro rfl; exact hfg0 (hB.diag _)
    have hne : (Sum.inr f : I6 K R) ≠ Sum.inr g := by simpa using hfg
    obtain ⟨c, W₀, hW₀, hc⟩ : ∃ (c : ℤ) (W₀ : List (Gad K R)),
        gmutateSeq (W₀.map gd) B = B + c • sh (Sum.inr f) (Sum.inr g) ∧
        ((B (Sum.inr f) (Sum.inr g) < 0 ∧ c = 8) ∨ (0 < B (Sum.inr f) (Sum.inr g) ∧ c = -8)) := by
      rcases lt_or_gt_of_ne hfg0 with hneg | hpos
      · exact ⟨8, gadWord f g, gmutateSeq_gadWord hB hfg (hpr _), Or.inl ⟨hneg, rfl⟩⟩
      · refine ⟨-8, (gadWord f g).reverse, ?_, Or.inr ⟨hpos, rfl⟩⟩
        rw [gmutateSeq_gadWord_rev hB hfg (hpr _)]
        ext x y; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]; ring
    have hc8 : (8 : ℤ) ∣ c := by rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
    have hlt := ffMass_add_sh_lt hB hfg (h8 f g) hc
    rw [hn] at hlt
    obtain ⟨W', hW'⟩ := ih _ hlt (hB.add_sh hne c) (fun p => (hpr p).add_sh f g c)
      (fun f' g' => by
        simp only [add_apply, smul_apply, smul_eq_mul]
        exact dvd_add (h8 f' g') (Dvd.dvd.mul_right hc8 _)) rfl
    refine ⟨W₀ ++ W', ?_⟩
    rw [List.map_append, gmutateSeq_append, hW₀, hW', zeroFF_add_sh]

end Mass

/-! ### Main-component words do not touch the gadgets -/

lemma GadPristine.gmutate_kp {B : Matrix (I6 K R) (I6 K R) ℤ} {p : Fr K R × Fr K R}
    (h : GadPristine B p) (c : Kp K) : GadPristine (gmutate (kp c) B) p where
  row i y := by
    have h0 : B (gd (p, i)) (kp c) = 0 := by rw [h.row]; rfl
    rw [gmutate_apply]
    split_ifs with hy
    · rcases hy with hy | hy
      · simp at hy
      · rw [hy, h0, neg_zero]; rfl
    · rw [h0, corr_zero_left, add_zero, h.row]
  col i y := by
    have h0 : B (kp c) (gd (p, i)) = 0 := by rw [h.col]; simp [gadEntry]
    rw [gmutate_apply]
    split_ifs with hy
    · rcases hy with hy | hy
      · rw [hy, h0, neg_zero]; simp [gadEntry]
      · simp at hy
    · rw [h0, corr_zero_right, add_zero, h.col]

lemma GadPristine.gmutateSeq_kp {B : Matrix (I6 K R) (I6 K R) ℤ} {p : Fr K R × Fr K R}
    (h : GadPristine B p) : ∀ ks : List (Kp K), GadPristine (gmutateSeq (ks.map (kp (R := R))) B) p
  | [] => h
  | c :: ks => by
    simp only [List.map_cons, gmutateSeq_cons]
    exact (h.gmutate_kp c).gmutateSeq_kp ks

/-! ### (⟸) of §6 -/

theorem mutEquivFix_of_reach5 [Fintype K] [Fintype R] {E : Matrix K K ℤ} (hE : EHyp E)
    {X Y : R → K → ℤ} (h : Reach5 E X Y) : MutEquivFix (M6 E X) (M6 E Y) := by
  obtain ⟨ks, σ, hsh⟩ := h
  have hB₁ : GIsSkew (gmutateSeq (ks.map (kp (R := R))) (M6 E X)) :=
    (M6_skew hE.skew X).gmutateSeq _
  have hpr : ∀ p, GadPristine (gmutateSeq (ks.map (kp (R := R))) (M6 E X)) p :=
    fun p => (gadPristine_M6 E X p).gmutateSeq_kp ks
  have h8 : ∀ f g, 8 ∣ gmutateSeq (ks.map (kp (R := R))) (M6 E X) (Sum.inr f) (Sum.inr g) :=
    fun f g => dvd_trans (by norm_num) (ff_mod16 E X ks f g)
  obtain ⟨W, hW⟩ := ff_correct hB₁ hpr h8
  refine ⟨ks.map Sum.inl ++ W.map Sum.inr, σ.sumCongr 1, ?_⟩
  have hmap : (ks.map Sum.inl ++ W.map Sum.inr).map (Sum.inl : Act K R → I6 K R) =
      ks.map (kp (R := R)) ++ W.map gd := by
    simp [List.map_map, Function.comp_def]
  rw [hmap, gmutateSeq_append, hW]
  ext x y
  rcases x with (a | g) | h <;> rcases y with (b | g') | h'
  · simp [hsh.kk]
  · simp [(hsh.gad a g').1]
  · rw [zeroFF_inl, hB₁, ]
    cases h' with
    | inl s => simp [hsh.mark]
    | inr c => simp [hsh.data]
  · simp [(hsh.gad b g).2]
  · simp only [zeroFF_inl, grelabel_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      Equiv.Perm.coe_one, id_eq]
    rw [(hpr g.1).row g.2, M6_gd_row]
  · simp only [zeroFF_inl, grelabel_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      Equiv.Perm.coe_one, id_eq]
    rw [(hpr g.1).row g.2, M6_gd_row]
  · cases h with
    | inl s => simp [hsh.mark]
    | inr c => simp [hsh.data]
  · simp only [zeroFF_inr_inl, grelabel_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      Equiv.Perm.coe_one, id_eq]
    rw [(hpr g'.1).col g'.2, M6_gd_col]
  · simp


/-! ### (⟹) of §6: block diagonality, main-row locality, connectivity -/

/-- No main–gadget edges and no edges between distinct gadgets. -/
structure BD (B : Matrix (I6 K R) (I6 K R) ℤ) : Prop where
  kg : ∀ a g, B (kp a) (gd g) = 0
  gk : ∀ a g, B (gd g) (kp a) = 0
  gg : ∀ g g' : Gad K R, g.1 ≠ g'.1 → B (gd g) (gd g') = 0

lemma bd_M6 (E : Matrix K K ℤ) (d : R → K → ℤ) : BD (M6 E d) where
  kg _ _ := rfl
  gk _ _ := rfl
  gg g g' h := by simp [h]

lemma BD.gmutate {B : Matrix (I6 K R) (I6 K R) ℤ} (hB : BD B) (x : Act K R) :
    BD (gmutate (Sum.inl x) B) where
  kg a g := by
    rw [gmutate_apply]
    by_cases hc : (kp a : I6 K R) = Sum.inl x ∨ (gd g : I6 K R) = Sum.inl x
    · rw [if_pos hc, hB.kg, neg_zero]
    · rw [if_neg hc, hB.kg, zero_add]
      rcases x with c | q
      · exact (congrArg _ (hB.kg c g)).trans (corr_zero_right _)
      · exact (congrArg (fun z => corr z _) (hB.kg a q)).trans (corr_zero_left _)
  gk a g := by
    rw [gmutate_apply]
    by_cases hc : (gd g : I6 K R) = Sum.inl x ∨ (kp a : I6 K R) = Sum.inl x
    · rw [if_pos hc, hB.gk, neg_zero]
    · rw [if_neg hc, hB.gk, zero_add]
      rcases x with c | q
      · exact (congrArg (fun z => corr z _) (hB.gk c g)).trans (corr_zero_left _)
      · exact (congrArg _ (hB.gk a q)).trans (corr_zero_right _)
  gg g g' hne := by
    rw [gmutate_apply]
    by_cases hc : (gd g : I6 K R) = Sum.inl x ∨ (gd g' : I6 K R) = Sum.inl x
    · rw [if_pos hc, hB.gg g g' hne, neg_zero]
    · rw [if_neg hc, hB.gg g g' hne, zero_add]
      rcases x with c | q
      · exact (congrArg (fun z => corr z _) (hB.gk c g)).trans (corr_zero_left _)
      · by_cases hq : g.1 = q.1
        · have : q.1 ≠ g'.1 := hq ▸ hne
          exact (congrArg _ (hB.gg q g' this)).trans (corr_zero_right _)
        · exact (congrArg (fun z => corr z _) (hB.gg g q hq)).trans (corr_zero_left _)

lemma BD.gmutateSeq {B : Matrix (I6 K R) (I6 K R) ℤ} (hB : BD B) :
    ∀ ks : List (Act K R), BD (gmutateSeq (ks.map Sum.inl) B)
  | [] => hB
  | x :: ks => by
    simp only [List.map_cons, gmutateSeq_cons]
    exact (hB.gmutate x).gmutateSeq ks

lemma gmutate_kp_row_congr {B B' : Matrix (I6 K R) (I6 K R) ℤ}
    (h : ∀ a y, B (kp a) y = B' (kp a) y) (c : Kp K) (a : Kp K) (y : I6 K R) :
    gmutate (kp c) B (kp a) y = gmutate (kp c) B' (kp a) y := by
  rw [gmutate_apply, gmutate_apply, h a y, h a (kp c), h c y]

lemma gmutate_gd_row {B : Matrix (I6 K R) (I6 K R) ℤ} (hB : BD B) (q : Gad K R) (a : Kp K)
    (y : I6 K R) : gmutate (gd q) B (kp a) y = B (kp a) y := by
  rw [gmutate_apply]
  by_cases hc : (kp a : I6 K R) = gd q ∨ y = gd q
  · rw [if_pos hc]
    rcases hc with hc | rfl
    · simp at hc
    · rw [hB.kg, neg_zero]
  · rw [if_neg hc, hB.kg, corr_zero_left, add_zero]

lemma gmutateSeq_kp_row_congr {B B' : Matrix (I6 K R) (I6 K R) ℤ}
    (h : ∀ a y, B (kp a) y = B' (kp a) y) :
    ∀ (L : List (Kp K)) (a : Kp K) (y : I6 K R),
      gmutateSeq (L.map (kp (R := R))) B (kp a) y = gmutateSeq (L.map (kp (R := R))) B' (kp a) y := by
  intro L
  induction L generalizing B B' with
  | nil => exact h
  | cons c L ih =>
    simp only [List.map_cons, gmutateSeq_cons]
    exact ih (gmutate_kp_row_congr h c)

/-- The main-component letters of a word of active letters. -/
def kpPart (ks : List (Act K R)) : List (Kp K) :=
  ks.filterMap fun x => match x with
    | Sum.inl a => some a
    | Sum.inr _ => none

/-- The main rows only depend on the main-component letters. -/
lemma gmutateSeq_kp_row {B : Matrix (I6 K R) (I6 K R) ℤ} (hB : BD B) :
    ∀ (ks : List (Act K R)) (a : Kp K) (y : I6 K R),
      gmutateSeq (ks.map Sum.inl) B (kp a) y = gmutateSeq ((kpPart ks).map (kp (R := R))) B (kp a) y := by
  intro ks
  induction ks generalizing B with
  | nil => intro a y; rfl
  | cons x ks ih =>
    rcases x with c | q
    · intro a y
      simp only [List.map_cons, gmutateSeq_cons, kpPart, List.filterMap_cons]
      exact ih (hB.gmutate (Sum.inl c)) a y
    · intro a y
      simp only [List.map_cons, gmutateSeq_cons, kpPart, List.filterMap_cons]
      rw [ih (hB.gmutate (Sum.inr q)) a y]
      exact gmutateSeq_kp_row_congr (gmutate_gd_row hB q) _ a y

/-- The main component is connected. -/
def KpConn (B : Matrix (I6 K R) (I6 K R) ℤ) : Prop :=
  ∀ a b : Kp K, Relation.ReflTransGen (fun a b => B (kp a) (kp b) ≠ 0) a b

omit [DecidableEq K] [DecidableEq R] in
lemma KpConn.of_rows {B B' : Matrix (I6 K R) (I6 K R) ℤ} (h : KpConn B)
    (hrow : ∀ a b, B (kp a) (kp b) = B' (kp a) (kp b)) : KpConn B' := by
  intro a b
  refine Relation.ReflTransGen.mono (fun x y hxy => ?_) (h a b)
  rwa [← hrow]

lemma KpConn.gmutate_kp {B : Matrix (I6 K R) (I6 K R) ℤ} (h : KpConn B) (c : Kp K) :
    KpConn (gmutate (kp c) B) := by
  have edge : ∀ a b, B (kp a) (kp b) ≠ 0 →
      Relation.ReflTransGen (fun a b => gmutate (kp c) B (kp a) (kp b) ≠ 0) a b := by
    intro a b hab
    by_cases hc : (kp a : I6 K R) = kp c ∨ (kp b : I6 K R) = kp c
    · refine Relation.ReflTransGen.single ?_
      rw [gmutate_apply, if_pos hc, neg_ne_zero]; exact hab
    · by_cases hz : gmutate (kp c) B (kp a) (kp b) = 0
      · rw [gmutate_apply, if_neg hc] at hz
        have h1 : B (kp a) (kp c) ≠ 0 := by
          intro e; rw [e, corr_zero_left, add_zero] at hz; exact hab hz
        have h2 : B (kp c) (kp b) ≠ 0 := by
          intro e; rw [e, corr_zero_right, add_zero] at hz; exact hab hz
        refine Relation.ReflTransGen.head (b := c) ?_ (Relation.ReflTransGen.single ?_)
        · rw [gmutate_apply_right, neg_ne_zero]; exact h1
        · rw [gmutate_apply_left, neg_ne_zero]; exact h2
      · exact Relation.ReflTransGen.single hz
  intro a b
  induction h a b with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.trans (edge _ _ hbc)

lemma KpConn.gmutateSeq {B : Matrix (I6 K R) (I6 K R) ℤ} (hB : BD B) (h : KpConn B) :
    ∀ ks : List (Act K R), KpConn (gmutateSeq (ks.map Sum.inl) B)
  | [] => h
  | x :: ks => by
    simp only [List.map_cons, gmutateSeq_cons]
    rcases x with c | q
    · exact (h.gmutate_kp c).gmutateSeq (hB.gmutate _) ks
    · exact (h.of_rows (fun a b => (gmutate_gd_row hB q a (kp b)).symm)).gmutateSeq
        (hB.gmutate _) ks

lemma sgn_ne_zero (b : Bool) : sgn b ≠ 0 := by cases b <;> simp

lemma kpConn_M6 [Fintype K] [Fintype R] {E : Matrix K K ℤ} (hE : EHyp E) (d : R → K → ℤ) :
    KpConn (M6 E d) := by
  have edge : ∀ a b : Kp K, E a.1 b.1 ≠ 0 → M6 E d (kp a) (kp b) ≠ 0 := by
    intro a b h
    simp only [M6_kp_kp, B0]
    exact mul_ne_zero (mul_ne_zero (sgn_ne_zero _) (sgn_ne_zero _)) h
  intro a b
  rcases hE.conn a.1 b.1 with h | ⟨u, h1, h2⟩
  · exact Relation.ReflTransGen.single (edge a b h)
  · exact Relation.ReflTransGen.head (b := (u, false)) (edge a (u, false) h1)
      (Relation.ReflTransGen.single (edge (u, false) b h2))

/-- The block of an active vertex: the main component, or a gadget. -/
def blk : Act K R → Option (Fr K R × Fr K R) := fun x => match x with
  | Sum.inl _ => none
  | Sum.inr g => some g.1

lemma blk_eq_of_ne {E : Matrix K K ℤ} {d : R → K → ℤ} {x y : Act K R}
    (h : M6 E d (Sum.inl x) (Sum.inl y) ≠ 0) : blk x = blk y := by
  rcases x with a | g <;> rcases y with b | g'
  · rfl
  · exact absurd rfl h
  · exact absurd rfl h
  · simp only [M6_gd_gd] at h
    simp only [blk]
    by_cases hg : g.1 = g'.1
    · rw [hg]
    · rw [if_neg hg] at h; exact absurd rfl h

/-- **§6, (⟹).** -/
theorem reach5_of_mutEquivFix [Fintype K] [Fintype R] {E : Matrix K K ℤ} (hE : EHyp E)
    {X Y : R → K → ℤ} (h : MutEquivFix (M6 E X) (M6 E Y)) : Reach5 E X Y := by
  obtain ⟨ks, π, hks⟩ := h
  have hC : KpConn (gmutateSeq (ks.map Sum.inl) (M6 E X)) :=
    (kpConn_M6 hE X).gmutateSeq (bd_M6 E X) ks
  -- block constancy along the main component
  have hblk : ∀ a b, blk (π (Sum.inl a)) = blk (π (Sum.inl b)) := by
    intro a b
    induction hC a b with
    | refl => rfl
    | tail _ hbc ih =>
      rw [ih]
      apply blk_eq_of_ne (E := E) (d := Y)
      rw [hks] at hbc
      simpa [Equiv.Perm.sumCongr_apply] using hbc
  -- the main component is mapped into itself
  have hnone : ∀ a, blk (π (Sum.inl a)) = none := by
    by_contra hcon
    push Not at hcon
    obtain ⟨a₀, ha₀⟩ := hcon
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 ha₀
    have hall : ∀ a, ∃ i : Fin 4, π (Sum.inl a) = Sum.inr (p, i) := by
      intro a
      have hb : blk (π (Sum.inl a)) = some p := by rw [hblk a a₀, hp]
      rcases hpa : π (Sum.inl a) with b | ⟨q, i⟩
      · rw [hpa] at hb; simp [blk] at hb
      · rw [hpa] at hb; simp only [blk, Option.some.injEq] at hb
        exact ⟨i, by rw [hb]⟩
    choose F hF using hall
    have hinj : Function.Injective F := by
      intro a a' he
      have : π (Sum.inl a) = π (Sum.inl a') := by rw [hF, hF, he]
      simpa using π.injective this
    have hcard := Fintype.card_le_of_injective F hinj
    simp only [Kp, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hcard
    have := hE.card
    omega
  have hK : ∀ a, ∃ b, π (Sum.inl a) = Sum.inl b := by
    intro a
    have := hnone a
    rcases hpa : π (Sum.inl a) with b | q
    · exact ⟨b, rfl⟩
    · rw [hpa] at this; simp [blk] at this
  choose f hf using hK
  have hfinj : Function.Injective f := by
    intro a a' he
    have : π (Sum.inl a) = π (Sum.inl a') := by rw [hf, hf, he]
    simpa using π.injective this
  set σ := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj) with hσ
  have hσa : ∀ a, π (Sum.inl a) = Sum.inl (σ a) := fun a => hf a
  have hgad : ∀ g, ∃ g', π (Sum.inr g) = Sum.inr g' := by
    intro g
    rcases hpg : π (Sum.inr g) with b | g'
    · obtain ⟨a, rfl⟩ := σ.surjective b
      rw [← hσa a] at hpg
      exact absurd (π.injective hpg) (by simp)
    · exact ⟨g', rfl⟩
  have hB₁ : GIsSkew (gmutateSeq ((kpPart ks).map (kp (R := R))) (M6 E X)) :=
    (M6_skew hE.skew X).gmutateSeq _
  have hrow : ∀ a y, gmutateSeq ((kpPart ks).map (kp (R := R))) (M6 E X) (kp a) y =
      M6 E Y (Sum.inl (π (Sum.inl a))) ((π.sumCongr 1) y) := by
    intro a y
    rw [← gmutateSeq_kp_row (bd_M6 E X), hks]
    rfl
  refine ⟨kpPart ks, σ, ?_⟩
  constructor
  · intro a b
    rw [hrow, hσa]
    simp [hσa]
  · intro s a
    rw [hB₁ (kp a) (mk s), hrow, hσa]
    simp
  · intro c a
    rw [hB₁ (kp a) (dr c), hrow, hσa]
    simp
  · intro a g
    obtain ⟨g', hg'⟩ := hgad g
    have h1 : gmutateSeq ((kpPart ks).map (kp (R := R))) (M6 E X) (kp a) (gd g) = 0 := by
      rw [hrow, hσa]
      simp [hg']
    refine ⟨h1, ?_⟩
    rw [hB₁ (kp a) (gd g), h1, neg_zero]

/-- **§6.** -/
theorem mutEquivFix_iff_reach5 [Fintype K] [Fintype R] {E : Matrix K K ℤ} (hE : EHyp E)
    (X Y : R → K → ℤ) : MutEquivFix (M6 E X) (M6 E Y) ↔ Reach5 E X Y :=
  ⟨reach5_of_mutEquivFix hE, mutEquivFix_of_reach5 hE⟩

end Tang
