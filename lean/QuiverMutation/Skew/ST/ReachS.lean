import QuiverMutation.Skew.ST.OnlyIfS
import QuiverMutation.Skew.ST.BraidS

/-!
# Reachability calculus for species (port of `ST/Reach.lean`)

Reduces the "if" half of [ST, Thm 1.4] for skew-symmetrizable `B⁰` to the connectivity statement
`NCConnectedS S B0` (every noncrossing family with real-root classes reaches a signed-simple family by
noncrossing mutations).

Species change: class mutation is label-free, `cmutL d B0 i c j = c j + [ε ω(c_i, c_j)/d(c_i)]₊ c_i` with
`d(c_i) = (c_i, c_i)/2` (for `c`-vectors `d(c_i) = d_i`, `rootLen_cvec`; for classes of noncrossing families
`d([V_i]) = dim End(V_i)`), so that relabelling is harmless.
-/

namespace QuiverMutation.Skew

open Matrix QuiverMutation.SignCohSym
open QuiverMutation.ST (seedOf_append_singleton)

variable {n : ℕ} {d : Fin n → ℤ} {B0 : Mat n}

/-! ### Definitions -/

/-- `c` is, up to reordering, the `c`-vector family of a seed (the left side of `SpeyerThomasS`). -/
def Reachable (B0 : Mat n) (c : Fin n → Vec n) : Prop :=
  ∃ (ks : List (Fin n)) (ℓ : Equiv.Perm (Fin n)), ∀ a, (seedOf B0 ks).cvec (ℓ a) = c a

/-- All classes of the family are `±e_j`. -/
def IsSignedSimpleS {k : Type} [Field k] {S : SpeciesS k n} (V : Fin n → SRepS S) : Prop :=
  ∀ a, ∃ j, (V a).cls = simple j ∨ (V a).cls = -simple j

/-- **Connectivity**: every noncrossing family of `S` whose classes are real roots reaches a
signed-simple family by noncrossing mutations. -/
def NCConnectedS {k : Type} [Field k] (S : SpeciesS k n) (B0 : Mat n) : Prop :=
  ∀ V : Fin n → SRepS S, IsNoncrossingS V → (∀ a, IsRealRoot (cartan B0) (V a).cls) →
    ∃ is : List (Fin n), IsSignedSimpleS (is.foldl ncMut V)

/-- Label-free class mutation (`cmutS` with `d_i` replaced by `d(c_i)`). -/
def cmutL (d : Fin n → ℤ) (B0 : Mat n) (i : Fin n) (c : Fin n → Vec n) : Fin n → Vec n := fun j =>
  if j = i then -c i
  else c j + pos ((if Nonneg (c i) then 1 else -1) *
    (bil (Om d B0) (c i) (c j) / rootLen d B0 (c i))) • c i

/-! ### `cmutL` -/

section Cmut

lemma cmutL_self (i : Fin n) (c : Fin n → Vec n) : cmutL d B0 i c i = -c i := if_pos rfl

lemma cmutL_of_ne {i j : Fin n} (c : Fin n → Vec n) (hji : j ≠ i) :
    cmutL d B0 i c j = c j + pos ((if Nonneg (c i) then 1 else -1) *
      (bil (Om d B0) (c i) (c j) / rootLen d B0 (c i))) • c i := if_neg hji

lemma cmutL_eq_cmutS {i : Fin n} {c : Fin n → Vec n} (h : rootLen d B0 (c i) = d i) :
    cmutL d B0 i c = cmutS d B0 i c := by
  funext j; simp only [cmutL, cmutS, h]

lemma cmutL_comp_perm (ℓ : Equiv.Perm (Fin n)) (i : Fin n) (c : Fin n → Vec n) :
    cmutL d B0 i (c ∘ ℓ) = (cmutL d B0 (ℓ i) c) ∘ ℓ := by
  funext j
  by_cases hji : j = i
  · subst hji; simp [cmutL]
  · simp [cmutL, hji, ℓ.injective.ne hji]

lemma nonneg_neg_iff' {v : Vec n} : Nonneg (-v) ↔ Nonpos v := by
  simp [Nonneg, Nonpos]

lemma bil_om_self (h : IsSymz d B0) (x : Vec n) : bil (Om d B0) x x = 0 := by
  rw [bil_om_eq h, sub_self]

/-- **`cmutL` is an involution** on families that are sign-coherent at `i`, with `c i ≠ 0` and
`d(c_i) ∣ ω(c_i, c_j)`. -/
theorem cmutL_cmutL (h : IsSymz d B0) (i : Fin n) (c : Fin n → Vec n)
    (hsc : Nonneg (c i) ∨ Nonpos (c i)) (hne : c i ≠ 0)
    (hdiv : ∀ j, rootLen d B0 (c i) ∣ bil (Om d B0) (c i) (c j)) : cmutL d B0 i (cmutL d B0 i c) = c := by
  have hsgn : (if Nonneg (-c i) then (1 : ℤ) else -1) = -(if Nonneg (c i) then 1 else -1) := by
    by_cases h' : Nonneg (c i)
    · have h'' : ¬ Nonneg (-c i) := fun h'' =>
        hne (eq_zero_of_nonneg_of_nonpos h' (nonneg_neg_iff'.1 h''))
      rw [if_pos h', if_neg h'']
    · rw [if_neg h', if_pos (nonneg_neg_iff'.2 (hsc.resolve_left h')), neg_neg]
  funext j
  by_cases hji : j = i
  · subst hji; rw [cmutL_self, cmutL_self, neg_neg]
  rw [cmutL_of_ne _ hji, cmutL_self, cmutL_of_ne _ hji, hsgn, rootLen_neg]
  set p := pos ((if Nonneg (c i) then 1 else -1) * (bil (Om d B0) (c i) (c j) / rootLen d B0 (c i)))
  have key : bil (Om d B0) (-c i) (c j + p • c i) = -bil (Om d B0) (c i) (c j) := by
    have h0 := bil_om_self h (c i)
    simp only [bil] at h0 ⊢
    rw [mulVec_add, mulVec_smul, neg_dotProduct, dotProduct_add, dotProduct_smul, h0, smul_zero,
      add_zero]
  rw [key, Int.neg_ediv_of_dvd (hdiv j), neg_mul_neg, smul_neg, add_neg_cancel_right]

end Cmut

/-! ### `c`-vectors -/

section Cvec

/-- `d(c_a) = d_a` for the `c`-vectors of every seed. -/
theorem rootLen_cvec (h : IsSymz d B0) (hup : UpperLabelled B0) (ks : List (Fin n)) (a : Fin n) :
    rootLen d B0 ((seedOf B0 ks).cvec a) = d a := by
  obtain ⟨S, hS⟩ := exists_realizing h
  have hR : RealS S d B0 := ⟨h, hup, hS⟩
  obtain ⟨V, hV, -, hd, hc⟩ := exists_noncrossing_of_seedS hR ks
  rw [hc a, rootLen_cls hR (hV.isExc a), hd a]

/-- `c`-vectors of `seedOf B0 (ks ++ [i])` are `cmutL d B0 i` of those of `seedOf B0 ks`. -/
theorem cvec_seedOf_appendS (h : IsSymz d B0) (hup : UpperLabelled B0) (ks : List (Fin n)) (i : Fin n) :
    (seedOf B0 (ks ++ [i])).cvec = cmutL d B0 i (seedOf B0 ks).cvec := by
  rw [seedOf_append_singleton, cvec_mutate_eq_cmutS h ks (cvec_signCoherentS h hup ks) i,
    cmutL_eq_cmutS (rootLen_cvec h hup ks i)]

end Cvec

/-! ### Classes of noncrossing families mutate by `cmutL` -/

section NCClasses

variable {k : Type} [Field k] {S : SpeciesS k n}

/-- `d([V_i]) ∣ ω([V_i], [V_j])` in a noncrossing family. -/
lemma IsNoncrossingS.dvd_om (hR : RealS S d B0) {V : Fin n → SRepS S} (hV : IsNoncrossingS V)
    (i j : Fin n) : rootLen d B0 (V i).cls ∣ bil (Om d B0) (V i).cls (V j).cls := by
  have hI := hV.isExc i
  rw [rootLen_cls hR hI, bil_om_cls hR]
  exact Dvd.dvd.mul_left (dvd_sub (dvd_sub (dvd_hom_right hI _) (dvd_ext_right hI _))
    (dvd_sub (dvd_hom_left hI _) (dvd_ext_left hI _))) _

/-- **Classes mutate by the label-free rule**: `[ncMut V i] = cmutL d B0 i [V]`. -/
theorem IsNoncrossingS.cls_ncMutL (hR : RealS S d B0) {V : Fin n → SRepS S} (hV : IsNoncrossingS V)
    (i : Fin n) : (fun j => (Skew.ncMut V i j).cls) = cmutL d B0 i (fun j => (V j).cls) := by
  have hd : (homDimS (V i).X (V i).X : ℤ) = rootLen d B0 (V i).cls := (rootLen_cls hR (hV.isExc i)).symm
  funext j
  simp only [cmutL]
  by_cases hji : j = i
  · subst hji
    rw [if_pos rfl, hV.cls_ncMut_self]
  · rw [if_neg hji]
    rcases hV.s_eq i with hi | hi
    · rw [hV.pos_omega_pos hR hd hi hji, hV.cls_ncMut_of_ne_pos hR hi hji, hd]
    · rw [hV.pos_omega_neg hR hd hi hji, hV.cls_ncMut_of_ne_neg hR hi hji, hd]

end NCClasses

/-! ### Reachability is invariant under `cmutL` / `ncMut` -/

section Reach

/-- One more seed mutation: if `c` is reachable, so is `cmutL d B0 i c`. -/
theorem reachable_cmut (h : IsSymz d B0) (hup : UpperLabelled B0) {c : Fin n → Vec n}
    (hc : Reachable B0 c) (i : Fin n) : Reachable B0 (cmutL d B0 i c) := by
  obtain ⟨ks, ℓ, hc⟩ := hc
  refine ⟨ks ++ [ℓ i], ℓ, fun a => ?_⟩
  have hc' : (seedOf B0 ks).cvec ∘ ℓ = c := funext hc
  rw [cvec_seedOf_appendS h hup, ← hc', cmutL_comp_perm]
  rfl

/-- Class-level form of `reachable_cmut_iff`. -/
theorem reachable_cmut_iff' (h : IsSymz d B0) (hup : UpperLabelled B0) {c : Fin n → Vec n}
    (i : Fin n) (hsc : Nonneg (c i) ∨ Nonpos (c i)) (hne : c i ≠ 0)
    (hdiv : ∀ j, rootLen d B0 (c i) ∣ bil (Om d B0) (c i) (c j)) :
    Reachable B0 (cmutL d B0 i c) ↔ Reachable B0 c :=
  ⟨fun hr => cmutL_cmutL h i c hsc hne hdiv ▸ reachable_cmut h hup hr i,
    fun hr => reachable_cmut h hup hr i⟩

variable {k : Type} [Field k] {S : SpeciesS k n}

/-- **A noncrossing mutation preserves reachability, in both directions.** -/
theorem reachable_cmut_iff (hR : RealS S d B0) {V : Fin n → SRepS S}
    (hV : IsNoncrossingS V) (i : Fin n) :
    Reachable B0 (fun a => (ncMut V i a).cls) ↔ Reachable B0 (fun a => (V a).cls) := by
  rw [hV.cls_ncMutL hR i]
  exact reachable_cmut_iff' hR.1 hR.2.1 i (V i).cls_nonneg_or_nonpos (hV.cls_ne_zero i)
    (hV.dvd_om hR i)

/-- Iterated noncrossing mutation preserves noncrossing families. -/
theorem IsNoncrossingS.foldl_ncMut {V : Fin n → SRepS S} (hV : IsNoncrossingS V)
    (is : List (Fin n)) : IsNoncrossingS (is.foldl Skew.ncMut V) := by
  induction is generalizing V with
  | nil => exact hV
  | cons i is ih => exact ih (hV.ncMut i)

/-- Iterated noncrossing mutation preserves real-root classes. -/
theorem IsNoncrossingS.isRealRoot_foldl_ncMut (hR : RealS S d B0)
    {V : Fin n → SRepS S} (hV : IsNoncrossingS V) (hroot : ∀ a, IsRealRoot (cartan B0) (V a).cls)
    (is : List (Fin n)) : ∀ a, IsRealRoot (cartan B0) (is.foldl Skew.ncMut V a).cls := by
  induction is generalizing V with
  | nil => exact hroot
  | cons i is ih => exact ih (hV.ncMut i) (hV.isRealRoot_ncMut hR hroot i)

/-- Reachability along a list of noncrossing mutations. -/
theorem reachable_foldl_ncMut_iff (hR : RealS S d B0)
    {V : Fin n → SRepS S} (hV : IsNoncrossingS V) (is : List (Fin n)) :
    Reachable B0 (fun a => (is.foldl ncMut V a).cls) ↔ Reachable B0 (fun a => (V a).cls) := by
  induction is generalizing V with
  | nil => exact Iff.rfl
  | cons i is ih => exact (ih (hV.ncMut i)).trans (reachable_cmut_iff hR hV i)

end Reach

/-! ### Signed-simple families are reachable -/

section SignedSimple

lemma bil_simple_simple_apply (M : Mat n) (i j : Fin n) : bil M (simple i) (simple j) = M i j := by
  simp [bil, simple, mulVec, dotProduct, Pi.single_apply]

/-- **Mutating sinks first.** If `T` is a set of vertices with no arrow from `T` to its complement
(`b⁰_xl ≤ 0` for `x ∈ T`, `l ∉ T`), then mutating at the vertices of `T` in decreasing order
negates exactly their `c`-vectors. -/
theorem exists_seedOf_cvec_signed (h : IsSymz d B0) (hup : UpperLabelled B0)
    (T : Finset (Fin n)) (hT : ∀ x ∈ T, ∀ l ∉ T, B0 x l ≤ 0) :
    ∃ ks : List (Fin n),
      (seedOf B0 ks).cvec = fun l => if l ∈ T then -simple l else simple l := by
  induction T using Finset.induction_on_min with
  | empty =>
    refine ⟨[], funext fun l => ?_⟩
    ext r
    simp [Seed.cvec, simple, Pi.single_apply, Matrix.one_apply, eq_comm]
  | insert a s ha ih =>
    have has : a ∉ s := fun h' => lt_irrefl a (ha a h')
    obtain ⟨ks, hks⟩ := ih fun x hx l hl => by
      by_cases hla : l = a
      · subst hla
        have h1 := hup l x (ha x hx)
        have h2 := h.2 x l
        have := h.pos x
        have := h.pos l
        nlinarith
      · exact hT x (Finset.mem_insert_of_mem hx) l (by simp [hla, hl])
    refine ⟨ks ++ [a], ?_⟩
    rw [cvec_seedOf_appendS h hup, hks]
    funext l
    by_cases hla : l = a
    · subst hla
      rw [cmutL_self]
      simp [has]
    rw [cmutL_of_ne _ hla]
    simp only [if_neg has, if_pos (ST.simple_nonneg a), one_mul, rootLen_simple]
    have hda : d a ≠ 0 := (h.pos a).ne'
    by_cases hl : l ∈ s
    · have hpos : pos (bil (Om d B0) (simple a) (-simple l) / d a) = 0 := by
        have := hup a l (ha l hl)
        rw [ST.bil_neg_right, bil_simple_simple_apply, Om_apply, ← mul_neg,
          Int.mul_ediv_cancel_left _ hda]
        exact max_eq_right (by omega)
      rw [if_pos hl, hpos, zero_smul, add_zero, if_pos (Finset.mem_insert_of_mem hl)]
    · have hpos : pos (bil (Om d B0) (simple a) (simple l) / d a) = 0 := by
        have := hT a (Finset.mem_insert_self a s) l (by simp [hla, hl])
        rw [bil_simple_simple_apply, Om_apply, Int.mul_ediv_cancel_left _ hda]
        exact max_eq_right this
      have hl' : l ∉ insert a s := by simp [hla, hl]
      rw [if_neg hl, hpos, zero_smul, add_zero, if_neg hl']

variable {k : Type} [Field k] {S : SpeciesS k n}

/-- In a noncrossing family, a negative term with class `-e_x` and a positive term with class
`e_l` force "no arrow `x → l`": `b⁰_xl ≤ 0`. -/
lemma IsNoncrossingS.noArrow_of_signed (hR : RealS S d B0)
    {V : Fin n → SRepS S} (hV : IsNoncrossingS V) {a b : Fin n} {x l : Fin n}
    (ha : (V a).s = -1) (hb : (V b).s = 0) (hxa : (V a).cls = -simple x)
    (hlb : (V b).cls = simple l) : B0 x l ≤ 0 := by
  have h3 := hV.homDimS_eq_zero_of_neg_pos ha hb
  have hχ := bil_companionS_cls hR (V a) (V b)
  rw [h3.1, h3.2, hxa, hlb, ST.bil_neg_left, bil_simple_simple_apply] at hχ
  simp only [Nat.cast_zero, sub_self, mul_zero, neg_eq_zero] at hχ
  rw [companionS_eq_sub_toNat hR.1 hR.2.1] at hχ
  have hxl : x ≠ l := by
    rintro rfl
    simp only [if_pos rfl] at hχ
    have := hR.1.pos x
    have h0 : B0 x x = 0 := hR.1.diag x
    rw [h0] at hχ; simp at hχ; omega
  simp only [if_neg hxl, zero_sub, neg_eq_zero, mul_eq_zero] at hχ
  rcases hχ with h1 | h1
  · exact absurd h1 (hR.1.pos x).ne'
  · have := Int.toNat_eq_zero.1 (by exact_mod_cast h1)
    exact this

/-- **Signed-simple noncrossing families are reachable**: mutate at the negative vertices, sinks
first. -/
theorem reachable_of_signedSimple (hR : RealS S d B0)
    {V : Fin n → SRepS S} (hV : IsNoncrossingS V) (hs : IsSignedSimpleS V) :
    Reachable B0 (fun a => (V a).cls) := by
  choose π hπ using hs
  have hcls : ∀ a, (V a).cls = if (V a).s = -1 then -simple (π a) else simple (π a) := by
    intro a
    have hj1 : simple (π a) (π a) = 1 := by simp [simple]
    split_ifs with ha
    · rcases hπ a with h | h
      · have := SRepS.nonpos_cls_of_s_eq_neg_one ha (π a)
        rw [h, hj1] at this; omega
      · exact h
    · have ha' : (V a).s = 0 := (hV.s_eq a).resolve_right ha
      rcases hπ a with h | h
      · exact h
      · have := SRepS.nonneg_cls_of_s_eq_zero ha' (π a)
        rw [h, Pi.neg_apply, hj1] at this; omega
  have hinj : Function.Injective π := by
    intro a b hab
    by_contra hne
    rcases hπ a with ha | ha <;> rcases hπ b with hb | hb
    · exact hV.cls_ne hR hne (by rw [ha, hb, hab])
    · exact hV.cls_ne_neg hR hne (by rw [ha, hb, hab, neg_neg])
    · exact hV.cls_ne_neg hR hne (by rw [ha, hb, hab])
    · exact hV.cls_ne hR hne (by rw [ha, hb, hab])
  let ℓ : Equiv.Perm (Fin n) := Equiv.ofBijective π (Finite.injective_iff_bijective.1 hinj)
  have hℓ : ∀ a, ℓ a = π a := fun a => rfl
  let T : Finset (Fin n) := Finset.univ.filter fun x => (V (ℓ.symm x)).s = -1
  have hT : ∀ x ∈ T, ∀ l ∉ T, B0 x l ≤ 0 := by
    intro x hx l hl
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx hl
    have hb : (V (ℓ.symm l)).s = 0 := (hV.s_eq _).resolve_right hl
    refine hV.noArrow_of_signed hR hx hb ?_ ?_
    · rw [hcls, if_pos hx, ← hℓ, Equiv.apply_symm_apply]
    · rw [hcls, if_neg hl, ← hℓ, Equiv.apply_symm_apply]
  obtain ⟨ks, hks⟩ := exists_seedOf_cvec_signed hR.1 hR.2.1 T hT
  refine ⟨ks, ℓ, fun a => ?_⟩
  have hmem : ℓ a ∈ T ↔ (V a).s = -1 := by simp [T]
  rw [hks]
  show (if ℓ a ∈ T then -simple (ℓ a) else simple (ℓ a)) = (V a).cls
  rw [hcls a]
  by_cases h : (V a).s = -1
  · rw [if_pos (hmem.2 h), if_pos h, hℓ]
  · rw [if_neg (mt hmem.1 h), if_neg h, hℓ]

end SignedSimple

/-! ### From connectivity to the "if" half -/

section If

variable {k : Type} [Field k] {S : SpeciesS k n}

/-- **`NCConnectedS` makes every noncrossing family with real-root classes reachable.** -/
theorem reachable_of_connected (hR : RealS S d B0)
    (hc : NCConnectedS S B0) {V : Fin n → SRepS S} (hV : IsNoncrossingS V)
    (hroot : ∀ a, IsRealRoot (cartan B0) (V a).cls) : Reachable B0 (fun a => (V a).cls) := by
  obtain ⟨is, his⟩ := hc V hV hroot
  exact (reachable_foldl_ncMut_iff hR hV is).1
    (reachable_of_signedSimple hR (hV.foldl_ncMut is) his)

/-- **`NCConnectedS` ⇒ (conditions (1)–(3) ⇒ reachable).** -/
theorem reachable_of_conditions (hR : RealS S d B0)
    (hc : NCConnectedS S B0) (v : Fin n → Vec n)
    (h : (∀ a, IsRealRoot (cartan B0) (v a)) ∧
      (∀ a b, a ≠ b → SameSign (v a) (v b) → bil (symz d B0) (v a) (v b) ≤ 0) ∧
      (∃ τ : Equiv.Perm (Fin n), (∀ a b, a < b → ¬ (Nonpos (v (τ a)) ∧ Nonneg (v (τ b)))) ∧
        reflProdS d B0 (v ∘ τ) = coxeter B0)) :
    Reachable B0 v := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨V, hV, hcls⟩ := exists_noncrossing_of_conditions hR v h1 h2 h3
  have hr := reachable_of_connected hR hc hV fun a => hcls a ▸ h1 a
  rwa [show (fun a => (V a).cls) = v from funext hcls] at hr

/-- **For the descent**: a descent along an `ℕ`-valued measure proves `NCConnectedS`. -/
theorem ncConnected_of_measure (hR : RealS S d B0)
    (μ : (Fin n → SRepS S) → ℕ)
    (hμ : ∀ V : Fin n → SRepS S, IsNoncrossingS V → (∀ a, IsRealRoot (cartan B0) (V a).cls) →
      ¬ IsSignedSimpleS V → ∃ i, μ (ncMut V i) < μ V) :
    NCConnectedS S B0 := by
  suffices H : ∀ m, ∀ V : Fin n → SRepS S, μ V = m → IsNoncrossingS V →
      (∀ a, IsRealRoot (cartan B0) (V a).cls) →
        ∃ is : List (Fin n), IsSignedSimpleS (is.foldl ncMut V) from
    fun V => H _ V rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro V hm hV hroot
    by_cases hs : IsSignedSimpleS V
    · exact ⟨[], hs⟩
    · obtain ⟨i, hi⟩ := hμ V hV hroot hs
      obtain ⟨is, his⟩ := ih _ (hm ▸ hi) (ncMut V i) rfl (hV.ncMut i)
        (hV.isRealRoot_ncMut hR hroot i)
      exact ⟨i :: is, his⟩

end If

end QuiverMutation.Skew
