import QuiverMutation.Gabriel.Infinite

/-!
# Jordan families: loops, multiple edges and cycles have infinite type (GAB, part 2)

`jordanRep C d N`: `kᴺ` at every vertex of the quiver `C`, the nilpotent shift `J` on the designated arrow
`d`, identities on all other arrows. If the non-designated arrows connect `C`, it is indecomposable
(`jordanRep_isIndec`), because an idempotent endomorphism is then one idempotent `ê` of `kᴺ` commuting with
`J`, and such an `ê` is `0` or `1` (`idem_of_comm_shift`: `ker J` is a line, and every nonzero
`J`-invariant subspace meets it). Over any field.
-/

namespace QuiverMutation.Gabriel

open Module ST Matrix

variable {n : ℕ} {k : Type} [Field k]

/-! ### The nilpotent shift -/

section Shift

variable (k) in
/-- The nilpotent shift `(J x)_r = x_{r+1}`. -/
def shiftJ (N : ℕ) : (Fin N → k) →ₗ[k] (Fin N → k) where
  toFun x r := if h : (r : ℕ) + 1 < N then x ⟨r + 1, h⟩ else 0
  map_add' x y := by funext r; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c x := by funext r; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

variable {N : ℕ}

lemma shiftJ_apply (x : Fin N → k) (r : Fin N) :
    shiftJ k N x r = if h : (r : ℕ) + 1 < N then x ⟨r + 1, h⟩ else 0 := rfl

lemma shiftJ_iter (i : ℕ) (x : Fin N → k) (r : Fin N) :
    (shiftJ k N)^[i] x r = if h : (r : ℕ) + i < N then x ⟨r + i, h⟩ else 0 := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [shiftJ_apply]
    split_ifs <;> first | rfl | omega

lemma shiftJ_iter_N (x : Fin N → k) : (shiftJ k N)^[N] x = 0 := by
  funext r
  rw [shiftJ_iter, dif_neg (by omega)]
  rfl

variable (k) in
/-- The first basis vector. -/
def e0 (hN : 0 < N) : Fin N → k := Pi.single (⟨0, hN⟩ : Fin N) (1 : k)

lemma eq_of_shiftJ_zero (hN : 0 < N) {x : Fin N → k} (hx : shiftJ k N x = 0) :
    x = x ⟨0, hN⟩ • e0 k hN := by
  funext r
  by_cases hr : (r : ℕ) = 0
  · have : r = ⟨0, hN⟩ := Fin.ext hr
    subst this; simp [e0]
  · have h := congrFun hx ⟨r - 1, by omega⟩
    rw [shiftJ_apply, dif_pos (by simp only; omega)] at h
    have : (⟨(r : ℕ) - 1 + 1, by omega⟩ : Fin N) = r := Fin.ext (by simp only; omega)
    rw [this] at h
    rw [h, Pi.smul_apply, e0, Pi.single_eq_of_ne (fun h' => hr (by rw [h'])), smul_zero]
    rfl

lemma exists_iter_ker {x : Fin N → k} (hx : x ≠ 0) :
    ∃ i, (shiftJ k N)^[i] x ≠ 0 ∧ shiftJ k N ((shiftJ k N)^[i] x) = 0 := by
  classical
  have hex : ∃ i, (shiftJ k N)^[i + 1] x = 0 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; exact ⟨0, funext fun r => r.elim0⟩
    · exact ⟨N - 1, by rw [Nat.sub_add_cancel h]; exact shiftJ_iter_N x⟩
  let i := Nat.find hex
  refine ⟨i, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos i with h0 | hpos
    · rw [h0]; exact hx
    · have := Nat.find_min hex (show i - 1 < i by omega)
      rwa [Nat.sub_add_cancel hpos] at this
  · have := Nat.find_spec hex
    rwa [Function.iterate_succ_apply'] at this

lemma iter_comm (e : (Fin N → k) →ₗ[k] (Fin N → k)) (hc : shiftJ k N ∘ₗ e = e ∘ₗ shiftJ k N)
    (i : ℕ) (x : Fin N → k) : (shiftJ k N)^[i] (e x) = e ((shiftJ k N)^[i] x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    exact LinearMap.congr_fun hc _

lemma idem_aux (hN : 0 < N) (e : (Fin N → k) →ₗ[k] (Fin N → k)) (he : e ∘ₗ e = e)
    (hc : shiftJ k N ∘ₗ e = e ∘ₗ shiftJ k N) (hz : e (e0 k hN) = 0) : e = 0 := by
  by_contra hne
  obtain ⟨x, hx⟩ : ∃ x, e x ≠ 0 := by
    by_contra h; push Not at h; exact hne (LinearMap.ext h)
  obtain ⟨i, hi, hJ⟩ := exists_iter_ker (k := k) hx
  rw [iter_comm e hc] at hi hJ
  set y := e ((shiftJ k N)^[i] x) with hy
  have hey : e y = y := LinearMap.congr_fun he _
  have hy' := eq_of_shiftJ_zero hN hJ
  rw [hy', map_smul, hz, smul_zero] at hey
  exact hi (hy'.trans hey.symm)

/-- **An idempotent commuting with the nilpotent shift is `0` or `1`.** -/
theorem idem_of_comm_shift (hN : 0 < N) (e : (Fin N → k) →ₗ[k] (Fin N → k)) (he : e ∘ₗ e = e)
    (hc : shiftJ k N ∘ₗ e = e ∘ₗ shiftJ k N) : e = 0 ∨ e = LinearMap.id := by
  set z : Fin N → k := e0 k hN with hz
  have hJz : shiftJ k N z = 0 := by
    funext r; rw [shiftJ_apply]; split_ifs
    · rw [hz, e0, Pi.single_eq_of_ne (by intro h; have := congrArg Fin.val h; simp at this)]; rfl
    · rfl
  have hez : shiftJ k N (e z) = 0 := by
    have := LinearMap.congr_fun hc z
    simp only [LinearMap.comp_apply] at this
    rw [this, hJz, map_zero]
  set c := e z ⟨0, hN⟩ with hc'
  have hecz : e z = c • z := eq_of_shiftJ_zero hN hez
  have hcc : c * c = c := by
    have h1 : e (e z) = e z := LinearMap.congr_fun he z
    rw [hecz, map_smul, hecz, smul_smul] at h1
    have := congrFun h1 ⟨0, hN⟩
    simpa [hz, e0] using this
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 hcc with h0 | h1
  · left
    exact idem_aux hN e he hc (by rw [hecz, h0, zero_smul])
  · right
    have h' : LinearMap.id - e = 0 := by
      refine idem_aux hN (LinearMap.id - e) ?_ ?_ ?_
      · refine LinearMap.ext fun x => ?_
        have := LinearMap.congr_fun he x
        simp only [LinearMap.comp_apply] at this
        simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub, this]
        abel
      · refine LinearMap.ext fun x => ?_
        have := LinearMap.congr_fun hc x
        simp only [LinearMap.comp_apply] at this
        simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub, this]
      · rw [LinearMap.sub_apply, LinearMap.id_apply, ← hz, hecz, h1, one_smul, sub_self]
    exact (sub_eq_zero.1 h').symm

end Shift

/-! ### The Jordan representation -/

section JordanRep

variable {m : ℕ} (C : Mat m) (d : Arrow C)

variable (k) in
/-- `kᴺ` everywhere, `J` on the designated arrow `d`, the identity elsewhere. -/
def jordanRep (N : ℕ) : Rep k C where
  V _ := Fin N → k
  arr i j a := if (⟨i, j, a⟩ : Arrow C) = d then shiftJ k N else LinearMap.id

/-- Two vertices joined by a non-designated arrow (in either direction). -/
def NDAdj (a b : Fin m) : Prop :=
  ∃ p : Arrow C, p ≠ d ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a))

lemma jordanRep_dimv (N : ℕ) : (jordanRep k C d N).dimv = fun _ => (N : ℤ) := by
  funext i
  change ((finrank k (Fin N → k) : ℕ) : ℤ) = N
  rw [Module.finrank_fin_fun]

/-- **The Jordan representations are indecomposable** when the non-designated arrows connect `C`. -/
theorem jordanRep_isIndec {N : ℕ} (hN : 0 < N)
    (hconn : ∀ l, Relation.ReflTransGen (NDAdj C d) d.1 l) : IsIndec (jordanRep k C d N) := by
  refine isIndec_of_idem (fun h0 => ?_) fun e he => ?_
  · have := congrFun h0 d.1
    rw [jordanRep_dimv] at this
    simp at this; omega
  · -- all components agree
    have hstep : ∀ a b, NDAdj C d a b → e.1 a = e.1 b := by
      rintro a b ⟨⟨i, j, c⟩, hp, h⟩
      have hcomm := mem_HomSp.1 e.2 i j c
      simp only [jordanRep, if_neg hp, LinearMap.id_comp, LinearMap.comp_id] at hcomm
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcomm
      · exact hcomm.symm
    have hall : ∀ l, e.1 l = e.1 d.1 := fun l => by
      induction hconn l with
      | refl => rfl
      | tail _ hab ih => rw [← ih]; exact (hstep _ _ hab).symm
    have hc : shiftJ k N ∘ₗ e.1 d.1 = e.1 d.1 ∘ₗ shiftJ k N := by
      obtain ⟨i, j, c⟩ := d
      have hcomm := mem_HomSp.1 e.2 i j c
      simp only [jordanRep, if_pos rfl] at hcomm
      rw [hall j] at hcomm
      exact hcomm
    have hidem : e.1 d.1 ∘ₗ e.1 d.1 = e.1 d.1 := congrFun (congrArg Subtype.val he) d.1
    rcases idem_of_comm_shift hN _ hidem hc with h0 | h1
    · left; exact HomSp.ext' fun l x => by rw [hall l, h0]; rfl
    · right; exact HomSp.ext' fun l x => by rw [hall l, h1]; rfl

/-- **Infinite type from a Jordan family.** -/
theorem hasIndecSeq_jordan (hconn : ∀ l, Relation.ReflTransGen (NDAdj C d) d.1 l) :
    HasIndecSeq k C := by
  refine ⟨fun c => jordanRep k C d (c + 1), fun c => jordanRep_isIndec C d (Nat.succ_pos c) hconn,
    fun a b hab => ?_⟩
  have := congrFun hab d.1
  simp only [jordanRep_dimv] at this
  omega

end JordanRep

end QuiverMutation.Gabriel
