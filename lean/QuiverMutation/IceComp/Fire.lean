import QuiverMutation.IceComp.Config

/-!
# Packet moves (`ICEC-PROOF.md` §5 "Moves")

`run_fire`: firing a list `S` of residents of the packet of `q` flips `s` on `S` and moves every `w` by
`g_q T_q(nS w) g_q⁻¹`, where `nS w = Σ_{a ∈ S, B_aw > 0} e_a` (computed in the original state).
Rigidity (`Rigid`): if `g'_v = Θ g_v T_{t(v)}(corr v)` and `s'_v = σ_v s_v` on a set of vertices, then
entries, locations and views (up to a common shift of arms) among them are transported.
-/

namespace IceComp

open Tang Matrix QuiverMutation

variable {m : ℕ} {A : Matrix (Fin m) (Fin m) ℤ} {L : ℤ} {o : Fin m → Fin m → ℤ}

variable (A L o) in
/-- The total displacement of `w` when firing `S`. -/
def nS (c : Cfg m) (S : List (Vx m)) (w : Vx m) : Fin 8 → ℤ :=
  (S.map fun a => if 0 < mat A L o c a w then (Pi.single a.2 1 : Fin 8 → ℤ) else 0).sum

/-- `1_S`. -/
def oneS (S : List (Vx m)) : Fin 8 → ℤ := (S.map fun a => (Pi.single a.2 1 : Fin 8 → ℤ)).sum

/-- `σ_v = −1` on `S`, else `1`. -/
def sgnS (S : List (Vx m)) (v : Vx m) : ℤ := if v ∈ S then -1 else 1

lemma sgnS_sign (S : List (Vx m)) (v : Vx m) : sgnS S v = 1 ∨ sgnS S v = -1 := by
  unfold sgnS; split_ifs <;> simp

section
variable (hA : PairHyp A L) (ho : IsOrient o)
include hA ho

theorem run_fire {c : Cfg m} (hs : SignOK c) {q : Vx m} : ∀ (S : List (Vx m)), S.Nodup → (∀ a ∈ S, SL c q a) →
    (∀ v, (run A L o c S).s v = sgnS S v * c.s v) ∧
    ∀ w, (run A L o c S).g w = c.g q * ofi q.1 (nS A L o c S w) * (c.g q)⁻¹ * c.g w
  | [], _, _ => ⟨fun v => by simp [run, sgnS], fun w => by simp [run, nS, ofi_zero]⟩
  | a :: S, hnd, hSq => by
    have haq := hSq a List.mem_cons_self
    obtain ⟨ha1, ha, hah⟩ := haq
    have hfix : ∀ w, SL c q w → (step A L o c a).g w = c.g w := by
      intro w hw
      have : mat A L o c a w = 0 := mat_eq_zero_of_SL hA ho ((hSq a List.mem_cons_self).symm.trans hw)
      simp [step, this]
    have hSq1 : ∀ a' ∈ S, SL (step A L o c a) q a' := by
      intro a' ha'
      have h' := hSq a' (List.mem_cons_of_mem _ ha')
      obtain ⟨e, h, hh⟩ := h'
      exact ⟨e, h, by rw [hfix a' ⟨e, h, hh⟩, hfix q (SL.refl c q), hh]⟩
    obtain ⟨ih1, ih2⟩ := run_fire (signOK_step hA ho hs a) S (List.nodup_cons.1 hnd).2 hSq1
    have hnS : ∀ w, nS A L o (step A L o c a) S w = nS A L o c S w := by
      intro w; unfold nS; congr 1; apply List.map_congr_left; intro a' ha'
      have ha'a : a' ≠ a := fun e => (List.nodup_cons.1 hnd).1 (e ▸ ha')
      have h0 : mat A L o c a' a = 0 :=
        mat_eq_zero_of_SL hA ho ((hSq a' (List.mem_cons_of_mem _ ha')).symm.trans
          (hSq a List.mem_cons_self))
      rw [mat_step hA ho hs, gmutate_row_of_zero (Ne.symm ha'a) h0]
    refine ⟨fun v => ?_, fun w => ?_⟩
    · show (run A L o (step A L o c a) S).s v = _
      rw [ih1]
      by_cases hv : v = a
      · subst hv; simp [(List.nodup_cons.1 hnd).1, step, sgnS]
      · simp [hv, step, Function.update_of_ne hv, sgnS]
    · show (run A L o (step A L o c a) S).g w = _
      rw [ih2, hfix q (SL.refl c q), hnS]
      have hc1w : (step A L o c a).g w = c.g q * ofi q.1
          (if 0 < mat A L o c a w then (Pi.single a.2 1 : Fin 8 → ℤ) else 0) * (c.g q)⁻¹ * c.g w := by
        simp only [step]
        split_ifs with hp
        · rw [hah, ← ha1]
          have : c.g q * ofi q.1 ha * ofi q.1 (Pi.single a.2 1) * (c.g q * ofi q.1 ha)⁻¹ =
              c.g q * ofi q.1 (Pi.single a.2 1) * (c.g q)⁻¹ := by
            rw [mul_assoc (c.g q), ofi_comm]; group
          rw [this]
        · rw [ofi_zero]; group
      have hcons : nS A L o c (a :: S) w =
          (if 0 < mat A L o c a w then (Pi.single a.2 1 : Fin 8 → ℤ) else 0) + nS A L o c S w := by
        simp [nS]
      rw [hc1w, hcons, ofi_add, ofi_comm q.1 _ (nS A L o c S w)]; group

lemma nS_of_SL {c : Cfg m} {q w : Vx m} {S : List (Vx m)} (hSq : ∀ a ∈ S, SL c q a) (hw : SL c q w) :
    nS A L o c S w = 0 := by
  unfold nS
  rw [List.map_congr_left (g := fun _ => (0 : Fin 8 → ℤ))]
  · simp
  · intro a ha; rw [mat_eq_zero_of_SL hA ho ((hSq a ha).symm.trans hw)]; simp

variable {V : ℤ} (hB : Big A L V)
include hB

/-- In a homogeneous packet all residents have the same signs towards an outsider. -/
lemma sign_res {c : Cfg m} (hs : SignOK c) (h1 : I1 c) {q a w : Vx m} (hqa : SL c q a)
    (hr : rr c a = rr c q) (hw : ¬ SL c q w) : Int.sign (mat A L o c a w) = Int.sign (mat A L o c q w) := by
  have := psl hA ho hB hs h1 hqa hw
  rw [hr] at this
  have hr0 : rr c q ≠ 0 := by
    unfold rr; rcases hs q with e | e <;> rcases eps_sign q.2 with f | f <;> simp [e, f]
  exact (mul_right_cancel₀ hr0 this).symm

lemma nS_out {c : Cfg m} (hs : SignOK c) (h1 : I1 c) {q w : Vx m} {S : List (Vx m)}
    (hSq : ∀ a ∈ S, SL c q a) (hhom : ∀ a ∈ S, rr c a = rr c q) (hw : ¬ SL c q w) :
    nS A L o c S w = if 0 < mat A L o c q w then oneS S else 0 := by
  unfold nS oneS
  split_ifs with hp
  · congr 1; apply List.map_congr_left; intro a ha
    have := sign_res hA ho hB hs h1 (hSq a ha) (hhom a ha) hw
    rw [if_pos (Int.sign_pos_iff.1 (by rw [this]; exact Int.sign_pos_iff.2 hp))]
  · rw [List.map_congr_left (g := fun _ => (0 : Fin 8 → ℤ))]
    · simp
    · intro a ha
      have := sign_res hA ho hB hs h1 (hSq a ha) (hhom a ha) hw
      have : ¬ 0 < mat A L o c a w := fun h' => hp (Int.sign_pos_iff.1 (by rw [← this]; exact Int.sign_pos_iff.2 h'))
      simp [this]

end

/-! ### Rigidity -/

/-- `c'` is obtained from `c` on the vertices `P` by the isometry `Θ`, corrections in `H_{t(v)}`, and
sign changes `σ`. -/
structure Rigid (c c' : Cfg m) (P : Vx m → Prop) (Θ : Gam m) (corr : Vx m → Fin 8 → ℤ) (σ : Vx m → ℤ) :
    Prop where
  g : ∀ v, P v → c'.g v = Θ * c.g v * ofi v.1 (corr v)
  s : ∀ v, P v → c'.s v = σ v * c.s v

section Rigid
variable {c c' : Cfg m} {P : Vx m → Prop} {Θ : Gam m} {corr : Vx m → Fin 8 → ℤ} {σ : Vx m → ℤ}

lemma Rigid.hvec (R : Rigid c c' P Θ corr σ) {v : Vx m} (hv : P v) :
    IceComp.vec A L o c' v = σ v • act A L o Θ (IceComp.vec A L o c v) := by
  rw [IceComp.vec, IceComp.vec, R.g v hv, R.s v hv, act_mul, act_mul, act_ofi, tv_single_self', act_smul, smul_smul]

lemma Rigid.hmat (hA : PairHyp A L) (ho : IsOrient o) (R : Rigid c c' P Θ corr σ) {v w : Vx m}
    (hv : P v) (hw : P w) : IceComp.mat A L o c' v w = σ v * σ w * IceComp.mat A L o c v w := by
  show omega (P0 A L o) (IceComp.vec A L o c' v) (IceComp.vec A L o c' w) = _
  rw [R.hvec hv, R.hvec hw, omega_smul_left, omega_smul_right, omega_act hA ho]
  show _ = _ * omega (P0 A L o) (IceComp.vec A L o c v) (IceComp.vec A L o c w)
  ring

lemma Rigid.SL_iff (R : Rigid c c' P Θ corr σ) {v w : Vx m} (hv : P v) (hw : P w) :
    SL c' v w ↔ SL c v w := by
  unfold SL
  rw [R.g v hv, R.g w hw]
  refine and_congr_right fun e => ⟨fun ⟨h, hh⟩ => ⟨corr v + h - corr w, ?_⟩, fun ⟨h, hh⟩ => ⟨h - corr v + corr w, ?_⟩⟩
  · have h2 : c.g w = Θ⁻¹ * (Θ * c.g w * ofi w.1 (corr w)) * ofi w.1 (-corr w) := by
      rw [← ofi_inv]; group
    rw [h2, hh, ← e]; simp only [mul_assoc, ← ofi_add, inv_mul_cancel_left]
    congr 2
  · rw [hh, ← e]; simp only [mul_assoc, ← ofi_add]
    congr 3; abel

lemma Rigid.view (R : Rigid c c' P Θ corr σ) {p v : Vx m} (hp : P p) (hv : P v) {n x h}
    (hvw : View c p v n x h) : View c' p v (n - corr p) x (h + corr v) :=
  hvw.transport Θ (corr p) (corr v) (R.g p hp) (R.g v hv)

lemma Rigid.view' (R : Rigid c c' P Θ corr σ) {p v : Vx m} (hp : P p) (hv : P v) {n x h}
    (hvw : View c' p v n x h) : View c p v (n + corr p) x (h - corr v) := by
  have e1 : c.g p = Θ⁻¹ * c'.g p * ofi p.1 (-corr p) := by rw [R.g p hp, ← ofi_inv]; group
  have e2 : c.g v = Θ⁻¹ * c'.g v * ofi v.1 (-corr v) := by rw [R.g v hv, ← ofi_inv]; group
  have := hvw.transport Θ⁻¹ (-corr p) (-corr v) e1 e2
  rwa [sub_neg_eq_add, ← sub_eq_add_neg] at this

end Rigid

/-! ### `1_S` arithmetic -/

lemma mu_add (x y : Fin 8 → ℤ) : mu (x + y) = mu x + mu y := by
  simp [mu, add_mul, Finset.sum_add_distrib]

lemma mu_sub (x y : Fin 8 → ℤ) : mu (x - y) = mu x - mu y := by
  simp [mu, sub_mul, Finset.sum_sub_distrib]

lemma n1_add_le (x y : Fin 8 → ℤ) : n1 (x + y) ≤ n1 x + n1 y := by
  unfold n1; rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => abs_add_le _ _

lemma n1_sub_le (x y : Fin 8 → ℤ) : n1 (x - y) ≤ n1 x + n1 y := by
  have := n1_add_le x (-y); simp only [sub_eq_add_neg]
  have h : n1 (-y) = n1 y := by simp [n1]
  linarith

lemma oneS_cons (a : Vx m) (S : List (Vx m)) : oneS (a :: S) = Pi.single a.2 1 + oneS S := by
  simp [oneS]

lemma oneS_bounds : ∀ S : List (Vx m), n1 (oneS S) ≤ S.length ∧ 985 * 985 * S.length ≤ mu (oneS S)
  | [] => by simp [oneS, n1, mu]
  | a :: S => by
    obtain ⟨h1, h2⟩ := oneS_bounds S
    rw [oneS_cons]
    have e1 : n1 (Pi.single a.2 1 : Fin 8 → ℤ) = 1 := by
      unfold n1; rw [Finset.sum_eq_single a.2 (fun b _ hb => by simp [hb]) (by simp)]; simp
    have e2 : mu (Pi.single a.2 1 : Fin 8 → ℤ) = hh a.2 * hh a.2 := by
      unfold mu; rw [Finset.sum_eq_single a.2 (fun b _ hb => by simp [hb]) (by simp)]; simp
    have hp := hh_pos a.2
    refine ⟨le_trans (n1_add_le _ _) (by rw [e1]; simp; omega), ?_⟩
    rw [mu_add, e2]; simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; nlinarith

lemma good_oneS {S : List (Vx m)} (hS : S ≠ []) : Good (oneS S) ∧ 0 < mu (oneS S) := by
  obtain ⟨h1, h2⟩ := oneS_bounds S
  have hl : 1 ≤ S.length := List.length_pos_of_ne_nil hS
  have hμ : 0 < mu (oneS S) := by
    have : (1 : ℤ) ≤ S.length := by exact_mod_cast hl
    nlinarith
  refine ⟨⟨fun h0 => by rw [h0] at hμ; simp [mu] at hμ, ?_⟩, hμ⟩
  rw [abs_of_pos hμ]
  have : (S.length : ℤ) ≤ mu (oneS S) := by nlinarith
  linarith

/-- A good letter of negative `μ` stays good after subtracting `1_S`. -/
lemma good_sub_oneS {d : Fin 8 → ℤ} {S : List (Vx m)} (hS : S ≠ []) (hd : d = 0 ∨ (Good d ∧ mu d < 0)) :
    Good (d - oneS S) ∧ mu (d - oneS S) < 0 := by
  obtain ⟨⟨-, hg⟩, hμ⟩ := good_oneS hS
  obtain ⟨h1, -⟩ := oneS_bounds S
  have hlen : (S.length : ℤ) ≤ mu (oneS S) := by
    have := (oneS_bounds S).2; have : (0 : ℤ) ≤ S.length := by positivity
    nlinarith
  have hn1 : n1 (oneS S) ≤ mu (oneS S) := le_trans h1 hlen
  rcases hd with rfl | ⟨⟨hd0, hdg⟩, hdμ⟩
  · rw [zero_sub]
    have e : mu (-oneS S) = -mu (oneS S) := by simp [mu, Finset.sum_neg_distrib]
    refine ⟨good_neg (good_oneS hS).1, by rw [e]; linarith⟩
  · have hneg : mu (d - oneS S) < 0 := by rw [mu_sub]; linarith
    refine ⟨⟨fun h0 => by rw [h0] at hneg; simp [mu] at hneg, ?_⟩, hneg⟩
    rw [abs_of_neg hneg, mu_sub]
    have := n1_sub_le d (oneS S)
    rw [abs_of_neg hdμ] at hdg
    linarith

end IceComp
