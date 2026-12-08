import QuiverMutation.Kac.Fields
import QuiverMutation.Kac.MatRep

/-!
# Kac's theorem, S3d: Lang's theorem for `GL_m` over `\bar F_p` and descent (Lemmas C, D of KAC-PROOF.md)

* `lang`: for every invertible `g ∈ Mat_m(\bar F_p)` and `q = p^r` (`r ≠ 0`) there is an invertible `h` with
  `σ_q(h) = g h` (Speiser's argument: the `σ`-semilinear map `Ψ(v) = g⁻¹σ(v)` has `Ψ^N = 1` on `F_{q^N}ᵐ` for
  suitable `N`; its fixed vectors span by Artin's independence of the characters `σ^j|_{F_{q^N}}`).
* `descent`: a matrix representation `V` over `\bar F_p` with `σ_q(V) ≅ V` is isomorphic to one with entries in
  `F_q`.
-/

namespace QuiverMutation.KacThm

open Matrix

noncomputable section

variable (p : ℕ) [hp : Fact p.Prime]

section Lang

variable {m : ℕ} (r : ℕ)

/-- `σ` applied to a vector. -/
def vfrob (r : ℕ) (v : Fin m → Ω p) : Fin m → Ω p := fun i => frob p r (v i)

/-- The semilinear map `Ψ(v) = a σ(v)`. -/
def psi (a : Matrix (Fin m) (Fin m) (Ω p)) (v : Fin m → Ω p) : Fin m → Ω p := a *ᵥ vfrob p r v

/-- `Ψʲ(v) = P_j σʲ(v)`. -/
def Pm (a : Matrix (Fin m) (Fin m) (Ω p)) : ℕ → Matrix (Fin m) (Fin m) (Ω p)
  | 0 => 1
  | j + 1 => a * (Pm a j).map (frob p r)

lemma vfrob_vfrob (r s : ℕ) (v : Fin m → Ω p) : vfrob p r (vfrob p s v) = vfrob p (r + s) v := by
  funext i; simp only [vfrob, frob_add]

lemma vfrob_mulVec (r : ℕ) (A : Matrix (Fin m) (Fin m) (Ω p)) (v : Fin m → Ω p) :
    vfrob p r (A *ᵥ v) = A.map (frob p r) *ᵥ vfrob p r v := by
  funext i
  exact RingHom.map_mulVec (frob p r : Ω p →+* Ω p) A v i

lemma map_frob_mul {a b c : ℕ} (r : ℕ) (A : Matrix (Fin a) (Fin b) (Ω p)) (B : Matrix (Fin b) (Fin c) (Ω p)) :
    (A * B).map (frob p r) = A.map (frob p r) * B.map (frob p r) :=
  Matrix.map_mul (f := (frob p r : Ω p →+* Ω p))

lemma map_frob_map_frob (r s : ℕ) (A : Matrix (Fin m) (Fin m) (Ω p)) :
    (A.map (frob p s)).map (frob p r) = A.map (frob p (r + s)) := by
  ext i j; simp only [Matrix.map_apply]; exact (frob_add p r s _).symm

lemma psi_iterate (a : Matrix (Fin m) (Fin m) (Ω p)) (j : ℕ) (v : Fin m → Ω p) :
    (psi p r a)^[j] v = Pm p r a j *ᵥ vfrob p (r * j) v := by
  induction j with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Pm, Matrix.one_mulVec, Nat.mul_zero]
    funext i; exact (frob_zero p _).symm
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, psi, vfrob_mulVec, vfrob_vfrob, Matrix.mulVec_mulVec,
      show r * (j + 1) = r + r * j by ring]
    rfl

lemma psi_iterate_smul (a : Matrix (Fin m) (Fin m) (Ω p)) (j : ℕ) (c : Ω p) (v : Fin m → Ω p) :
    (psi p r a)^[j] (c • v) = frob p (r * j) c • (psi p r a)^[j] v := by
  rw [psi_iterate, psi_iterate, ← Matrix.mulVec_smul]
  congr 1
  funext i; simp [vfrob]

lemma psi_iterate_add (a : Matrix (Fin m) (Fin m) (Ω p)) (j : ℕ) (v w : Fin m → Ω p) :
    (psi p r a)^[j] (v + w) = (psi p r a)^[j] v + (psi p r a)^[j] w := by
  rw [psi_iterate, psi_iterate, psi_iterate, ← Matrix.mulVec_add]
  congr 1
  funext i; simp [vfrob]

lemma psi_iterate_sum (a : Matrix (Fin m) (Fin m) (Ω p)) (j : ℕ) {τ : Type*} (s : Finset τ)
    (v : τ → Fin m → Ω p) : (psi p r a)^[j] (∑ t ∈ s, v t) = ∑ t ∈ s, (psi p r a)^[j] (v t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [psi_iterate]
    have : vfrob p (r * j) (0 : Fin m → Ω p) = 0 := by
      funext i; exact map_zero (frob p (r * j))
    rw [this, Matrix.mulVec_zero]
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, psi_iterate_add, ih]

lemma Pm_add (a : Matrix (Fin m) (Fin m) (Ω p)) (j k : ℕ) :
    Pm p r a (j + k) = Pm p r a j * (Pm p r a k).map (frob p (r * j)) := by
  induction j with
  | zero =>
    rw [Nat.zero_add, Nat.mul_zero]
    show Pm p r a k = 1 * _
    rw [Matrix.one_mul]
    ext i j; simp only [Matrix.map_apply]; exact (frob_zero p _).symm
  | succ j ih =>
    rw [Nat.succ_add, Pm, ih, map_frob_mul, map_frob_map_frob, Pm, Matrix.mul_assoc,
      show r * (j + 1) = r + r * j by ring]

/-- Entries in a subfield stable under `σ`. -/
def EntriesIn (K : Subfield (Ω p)) (A : Matrix (Fin m) (Fin m) (Ω p)) : Prop := ∀ i j, A i j ∈ K

lemma Pm_entriesIn {K : Subfield (Ω p)} (hK : ∀ x ∈ K, frob p r x ∈ K)
    {a : Matrix (Fin m) (Fin m) (Ω p)} (ha : EntriesIn p K a) (j : ℕ) : EntriesIn p K (Pm p r a j) := by
  induction j with
  | zero =>
    intro i i'
    by_cases h : i = i' <;> simp [Pm, Matrix.one_apply, h, K.one_mem, K.zero_mem]
  | succ j ih =>
    intro i i'
    simp only [Pm, Matrix.mul_apply, Matrix.map_apply]
    exact K.sum_mem fun x _ => K.mul_mem (ha i x) (hK _ (ih x i'))

lemma isUnit_Pm {a : Matrix (Fin m) (Fin m) (Ω p)} (ha : IsUnit a) (j : ℕ) : IsUnit (Pm p r a j) := by
  induction j with
  | zero => exact isUnit_one
  | succ j ih =>
    exact ha.mul (ih.map ((frob p r : Ω p →+* Ω p).mapMatrix))

lemma map_frob_eq_self {t : ℕ} {A : Matrix (Fin m) (Fin m) (Ω p)} (hA : EntriesIn p (Fq p t) A)
    {u : ℕ} (hu : t ∣ u) : A.map (frob p u) = A := by
  ext i j
  exact (mem_Fq_iff_frob p).1 (Fq_mono p hu (hA i j))

lemma Pm_mul_pow {s : ℕ} {a : Matrix (Fin m) (Fin m) (Ω p)} (ha : EntriesIn p (Fq p (r * s)) a)
    (t : ℕ) : Pm p r a (s * t) = Pm p r a s ^ t := by
  have hP : EntriesIn p (Fq p (r * s)) (Pm p r a s) :=
    Pm_entriesIn p r (fun x hx => frob_mem_Fq p hx) ha s
  induction t with
  | zero => simp [Pm]
  | succ t ih =>
    rw [Nat.mul_succ, Pm_add, ih, map_frob_eq_self p hP (u := r * (s * t)) ⟨t, by ring⟩, pow_succ]

lemma finite_entriesIn (K : Subfield (Ω p)) [Finite K] :
    {A : Matrix (Fin m) (Fin m) (Ω p) | EntriesIn p K A}.Finite := by
  have : {A : Matrix (Fin m) (Fin m) (Ω p) | EntriesIn p K A} =
      Set.range (fun B : Matrix (Fin m) (Fin m) K => B.map K.subtype) := by
    ext A
    constructor
    · intro hA
      exact ⟨fun i j => ⟨A i j, hA i j⟩, by ext i j; rfl⟩
    · rintro ⟨B, rfl⟩ i j
      exact (B i j).2
  rw [this]
  exact Set.finite_range _

lemma exists_pow_eq_one {K : Subfield (Ω p)} [Finite K] {A : Matrix (Fin m) (Fin m) (Ω p)}
    (hA : EntriesIn p K A) (hu : IsUnit A) : ∃ t, t ≠ 0 ∧ A ^ t = 1 := by
  have hfin := finite_entriesIn p (m := m) K
  have hmem : ∀ t : ℕ, EntriesIn p K (A ^ t) := by
    intro t
    induction t with
    | zero =>
      intro i i'
      by_cases h : i = i' <;> simp [Matrix.one_apply, h, K.one_mem, K.zero_mem]
    | succ t ih =>
      intro i i'
      rw [pow_succ, Matrix.mul_apply]
      exact K.sum_mem fun x _ => K.mul_mem (ih i x) (hA x i')
  haveI := hfin.to_subtype
  obtain ⟨t1, t2, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun t : ℕ => (⟨A ^ t, hmem t⟩ : {A : Matrix (Fin m) (Fin m) (Ω p) | EntriesIn p K A}))
  have heq' : A ^ t1 = A ^ t2 := congrArg Subtype.val heq
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨t2 - t1, by omega, ?_⟩
    have : A ^ t1 * A ^ (t2 - t1) = A ^ t1 * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' h.le, ← heq', mul_one]
    exact (hu.pow t1).mul_left_cancel this
  · refine ⟨t1 - t2, by omega, ?_⟩
    have : A ^ t2 * A ^ (t1 - t2) = A ^ t2 * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' h.le, heq', mul_one]
    exact (hu.pow t2).mul_left_cancel this

/-- The characters `σ^j` (`j < N`) of `F_{q^N}` are distinct. -/
lemma frob_restrict_injective {N : ℕ} (hr : r ≠ 0) (hN : N ≠ 0) :
    Function.Injective (fun j : Fin N =>
      ((frob p (r * j) : Ω p →+* Ω p).toMonoidHom.comp (Fq p (r * N)).subtype.toMonoidHom :
        Fq p (r * N) →* Ω p)) := by
  intro j j' h
  by_contra hne
  wlog hlt : (j : ℕ) < j' generalizing j j'
  · exact this h.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (fun e => hne (Fin.ext e.symm)))
  have hd : (j' : ℕ) - j ≠ 0 := by omega
  -- every element of F_{q^N} is fixed by σ^{j'-j}
  have hsub : ∀ x : Fq p (r * N), (x : Ω p) ∈ Fq p (r * ((j' : ℕ) - j)) := by
    intro x
    have hx := congrArg (fun f => f x) h
    change frob p (r * j) (x : Ω p) = frob p (r * j') (x : Ω p) at hx
    rw [mem_Fq_iff_frob]
    have e1 : frob p (r * j') (x : Ω p) = frob p (r * j) (frob p (r * ((j' : ℕ) - j)) x) := by
      rw [← frob_add]; congr 1
      rw [← Nat.mul_add, Nat.add_sub_cancel' hlt.le]
    rw [e1] at hx
    exact (frob p (r * j)).injective hx.symm
  haveI : NeZero (r * ((j' : ℕ) - j)) := ⟨mul_ne_zero hr hd⟩
  have hcard : Nat.card (Fq p (r * N)) ≤ Nat.card (Fq p (r * ((j' : ℕ) - j))) :=
    Nat.card_le_card_of_injective (fun x => ⟨(x : Ω p), hsub x⟩)
      (fun x y h => Subtype.ext (congrArg (fun z : Fq p (r * ((j' : ℕ) - j)) => (z : Ω p)) h))
  rw [card_Fq p (mul_ne_zero hr hN), card_Fq p (mul_ne_zero hr hd)] at hcard
  have := (Nat.pow_le_pow_iff_right hp.out.one_lt).1 hcard
  have : (j' : ℕ) - j < N := by omega
  nlinarith [Nat.pos_of_ne_zero hr]

/-- **Lang's theorem for `GL_m`** (Lemma C): for invertible `g` there is an invertible `h` with
`σ_q(h) = g h`. -/
theorem lang {r : ℕ} (hr : r ≠ 0) (g : Matrix (Fin m) (Fin m) (Ω p)) (hg : IsUnit g) :
    ∃ h : Matrix (Fin m) (Fin m) (Ω p), IsUnit h ∧ h.map (frob p r) = g * h := by
  classical
  set a := g⁻¹ with ha_def
  have hau : IsUnit a := (Matrix.isUnit_nonsing_inv_iff).2 hg
  have hga : g * a = 1 := Matrix.mul_nonsing_inv g ((Matrix.isUnit_iff_isUnit_det g).1 hg)
  -- entries of `a` in a finite field `F_{q^s}`
  obtain ⟨t0, ht0, hent⟩ := exists_mem_Fq_finset p (Finset.univ.image fun ij : Fin m × Fin m => a ij.1 ij.2)
  set s := t0
  have ha : EntriesIn p (Fq p (r * s)) a := fun i j =>
    Fq_mono p (dvd_mul_left s r) (hent _ (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩))
  haveI : NeZero (r * s) := ⟨mul_ne_zero hr ht0⟩
  obtain ⟨t, ht, hPt⟩ := exists_pow_eq_one p (Pm_entriesIn p r (fun x hx => frob_mem_Fq p hx) ha s)
    (isUnit_Pm p r hau s)
  set N := s * t with hN_def
  have hN : N ≠ 0 := mul_ne_zero ht0 ht
  have hPN : Pm p r a N = 1 := by rw [Pm_mul_pow p r ha, hPt]
  set K' := Fq p (r * N)
  have haK' : EntriesIn p K' a := fun i j => Fq_mono p ⟨t, by ring⟩ (ha i j)
  -- Ψ^N = id on K'^m
  have hΨN : ∀ v : Fin m → Ω p, (∀ i, v i ∈ K') → (psi p r a)^[N] v = v := by
    intro v hv
    rw [psi_iterate, hPN, Matrix.one_mulVec]
    funext i; exact (mem_Fq_iff_frob p).1 (hv i)
  have hΨK : ∀ j (v : Fin m → Ω p), (∀ i, v i ∈ K') → ∀ i, (psi p r a)^[j] v i ∈ K' := by
    intro j
    induction j with
    | zero => intro v hv i; exact hv i
    | succ j ih =>
      intro v hv i
      rw [Function.iterate_succ_apply']
      simp only [psi, Matrix.mulVec, dotProduct, vfrob]
      exact K'.sum_mem fun x _ => K'.mul_mem (haK' i x) (frob_mem_Fq p (ih v hv x))
  -- fixed vectors with entries in K'
  set S : Set (Fin m → Ω p) := {v | psi p r a v = v ∧ ∀ i, v i ∈ K'}
  have hspan : Submodule.span (Ω p) S = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hfS⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    apply hf0
    -- f vanishes on K'^m
    have hvan : ∀ v : Fin m → Ω p, (∀ i, v i ∈ K') → f v = 0 := by
      intro v hv
      -- for c ∈ K', T(c) = Σ_{j<N} Ψʲ(c v) ∈ S
      have hT : ∀ c : K', ∑ j : Fin N, frob p (r * j) (c : Ω p) * f ((psi p r a)^[j] v) = 0 := by
        intro c
        have hmem : (∑ j : Fin N, (psi p r a)^[j] ((c : Ω p) • v)) ∈ S := by
          have hcv : ∀ i, ((c : Ω p) • v) i ∈ K' := fun i => K'.mul_mem c.2 (hv i)
          refine ⟨?_, fun i => ?_⟩
          · have h1 : psi p r a (∑ j : Fin N, (psi p r a)^[j] ((c : Ω p) • v)) =
                ∑ j : Fin N, (psi p r a)^[(j : ℕ) + 1] ((c : Ω p) • v) := by
              have := psi_iterate_sum p r a 1 Finset.univ (fun j : Fin N => (psi p r a)^[j] ((c : Ω p) • v))
              simp only [Function.iterate_one] at this
              rw [this]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Function.iterate_succ_apply']
            rw [h1]
            rw [Fin.sum_univ_eq_sum_range (fun j => (psi p r a)^[j + 1] ((c : Ω p) • v)),
              Fin.sum_univ_eq_sum_range (fun j => (psi p r a)^[j] ((c : Ω p) • v))]
            have e1 := Finset.sum_range_succ' (fun j => (psi p r a)^[j] ((c : Ω p) • v)) N
            have e2 := Finset.sum_range_succ (fun j => (psi p r a)^[j] ((c : Ω p) • v)) N
            have e3 := e1.symm.trans e2
            simp only [Function.iterate_zero, id_eq] at e3
            rw [hΨN _ hcv] at e3
            exact add_right_cancel e3
          · rw [Finset.sum_apply]
            exact K'.sum_mem fun j _ => hΨK j _ hcv i
        have := hfS (Submodule.subset_span hmem)
        rw [LinearMap.mem_ker, map_sum] at this
        rw [← this]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [psi_iterate_smul, map_smul, smul_eq_mul]
      -- Artin: the characters are linearly independent
      have hli := (linearIndependent_monoidHom (Fq p (r * N)) (Ω p)).comp _
        (frob_restrict_injective p r hr hN)
      have h0 := Fintype.linearIndependent_iff.1 hli (fun j => f ((psi p r a)^[j] v)) (by
        funext c
        simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
          Pi.zero_apply]
        rw [← hT c]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [MonoidHom.coe_comp, Function.comp_apply, RingHom.toMonoidHom_eq_coe,
          MonoidHom.coe_coe, RingHom.coe_coe]
        exact mul_comm _ _)
      have := h0 ⟨0, Nat.pos_of_ne_zero hN⟩
      simpa using this
    apply LinearMap.ext; intro v
    rw [pi_eq_sum_univ v, map_sum, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, hvan _ (fun i' => by
      by_cases h : i = i' <;> simp [h, K'.one_mem, K'.zero_mem]), smul_zero]
  -- extract a basis of fixed vectors
  obtain ⟨B, hBS, hBspan, hBli⟩ := exists_linearIndependent (Ω p) S
  rw [hspan] at hBspan
  haveI : Fintype B := hBli.setFinite.fintype
  let bas := Module.Basis.mk hBli (by rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, hBspan])
  have hcard : Fintype.card B = m := by
    have := Module.finrank_eq_card_basis bas
    simp only [Module.finrank_fin_fun] at this
    exact this.symm
  let e : Fin m ≃ B := (Fintype.equivFinOfCardEq hcard).symm
  let h : Matrix (Fin m) (Fin m) (Ω p) := Matrix.of fun i j => ((e j : B) : Fin m → Ω p) i
  have hcol : ∀ j, h.col j = ((e j : B) : Fin m → Ω p) := fun j => rfl
  refine ⟨h, ?_, ?_⟩
  · rw [← Matrix.linearIndependent_cols_iff_isUnit]
    have : h.col = (fun b : B => (b : Fin m → Ω p)) ∘ e := funext hcol
    rw [this]
    exact hBli.comp e e.injective
  · ext i j
    have hfix := (hBS (e j).2).1
    -- σ(v) = g Ψ(v) = g v
    have : vfrob p r ((e j : B) : Fin m → Ω p) = g *ᵥ ((e j : B) : Fin m → Ω p) := by
      conv_rhs => rw [← hfix]
      rw [psi, Matrix.mulVec_mulVec, hga, Matrix.one_mulVec]
    have := congrFun this i
    simp only [vfrob] at this
    simp only [Matrix.map_apply, Matrix.mul_apply]
    rw [show h i j = ((e j : B) : Fin m → Ω p) i from rfl, this]
    rfl

end Lang

section Descent

open ST Gabriel

variable {n : ℕ} {B0 : Mat n}

lemma map_frob_inv {m : ℕ} (r : ℕ) {h : Matrix (Fin m) (Fin m) (Ω p)} (hu : IsUnit h) :
    (h⁻¹).map (frob p r) = (h.map (frob p r))⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  rw [← map_frob_mul, Matrix.nonsing_inv_mul h ((Matrix.isUnit_iff_isUnit_det h).1 hu)]
  exact Matrix.map_one _ (map_zero _) (map_one _)

/-- **Descent** (Lemma D): a matrix representation over `ar F_p` isomorphic to its `σ_q`-twist is isomorphic
to a representation defined over `F_q`. -/
theorem descent {r : ℕ} (hr : r ≠ 0) {α : Fin n → ℕ} (M : MR (Ω p) B0 α)
    (hM : Nonempty (RepIso (ofM M) (ofM (MR.map (frob p r : Ω p →+* Ω p) M)))) :
    ∃ M' : MR (Fq p r) B0 α, Nonempty (RepIso (ofM M) (ofM (MR.map (Fq p r).subtype M'))) := by
  classical
  obtain ⟨g, g', hg, hg', hg'g, hgg'⟩ := (iso_ofM_iff _ _).1 hM
  have hgu : ∀ i, IsUnit (g i) := fun i =>
    (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse (hgg' i))
  choose h hu hh using fun i => lang p hr (g i) (hgu i)
  set M'' : MR (Ω p) B0 α := fun q =>
    ((h q.2.1)⁻¹ : Matrix (Fin (α q.2.1)) (Fin (α q.2.1)) (Ω p)) * M q * h q.1 with hM''
  have hdet : ∀ i, IsUnit (h i).det := fun i => (Matrix.isUnit_iff_isUnit_det _).1 (hu i)
  -- σ fixes M''
  have hfix : ∀ q, (M'' q).map (frob p r) = M'' q := by
    intro q
    obtain ⟨i, j, a⟩ := q
    have hMσ : (M ⟨i, j, a⟩).map (frob p r) = g j * M ⟨i, j, a⟩ * g' i := by
      have := hg ⟨i, j, a⟩
      simp only [MR.map] at this
      rw [this, Matrix.mul_assoc, hgg' i, Matrix.mul_one]
      rfl
    have hinv : ((h j).map (frob p r))⁻¹ = (h j)⁻¹ * g' j := by
      apply Matrix.inv_eq_left_inv
      rw [hh j, Matrix.mul_assoc, ← Matrix.mul_assoc (g' j), hg'g j, Matrix.one_mul,
        Matrix.nonsing_inv_mul _ (hdet j)]
    simp only [hM'']
    rw [map_frob_mul, map_frob_mul, map_frob_inv p r (hu j), hinv, hMσ, hh i]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (g' j) (g j), hg'g j, Matrix.one_mul, ← Matrix.mul_assoc (g' i) (g i),
      hg'g i, Matrix.one_mul]
  have hmem : ∀ q x y, M'' q x y ∈ Fq p r := fun q x y =>
    (mem_Fq_iff_frob p).2 (congrFun (congrFun (hfix q) x) y)
  refine ⟨fun q => Matrix.of fun x y => ⟨M'' q x y, hmem q x y⟩, ?_⟩
  have hmap : MR.map (Fq p r).subtype (fun q => Matrix.of fun x y => (⟨M'' q x y, hmem q x y⟩ : Fq p r))
      = M'' := by
    funext q; ext x y; rfl
  rw [hmap]
  refine (iso_ofM_iff _ _).2 ⟨fun i => ((h i)⁻¹ : Matrix (Fin (α i)) (Fin (α i)) (Ω p)), h, fun q => ?_, fun q => ?_, fun i => ?_, fun i => ?_⟩
  · simp only [hM'', Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hdet q.1), Matrix.mul_one]
  · simp only [hM'', ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hdet q.2.1), Matrix.one_mul]
  · exact Matrix.mul_nonsing_inv _ (hdet i)
  · exact Matrix.nonsing_inv_mul _ (hdet i)

end Descent

end

end QuiverMutation.KacThm
