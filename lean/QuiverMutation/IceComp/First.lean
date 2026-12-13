import QuiverMutation.IceComp.Escape

/-!
# The first move (`ICEC-PROOF.md` Theorem 5.1, "first move")

Firing a proper nonempty subset `S` of block `i` of the base: every block `j ≠ i` splits into its two
`ε_b o_ij`-halves at the locations `n_± H_j`, `n_γ = 1_{S ∩ {ε = γ}}`. Property (P) (`propP`, by `decide`)
makes the letter `n_+ − n_−` good. `einv_first`: the invariant `EInv` holds with apex value
`σ = sign Σ_{a∈S} ε_a h_a²`.
-/

namespace IceComp

open Tang Matrix QuiverMutation

variable {m : ℕ} {A : Matrix (Fin m) (Fin m) ℤ} {L : ℤ} {o : Fin m → Fin m → ℤ}

/-- (P), Boolean form. -/
theorem propP_bool : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
    (b0 || b1 || b2 || b3 || b4 || b5 || b6 || b7) = true →
    (b0 && b1 && b2 && b3 && b4 && b5 && b6 && b7) = false →
    (if b0 then (1017 * 1017 : ℤ) else 0) + (if b1 then 985 * 985 else 0) + (if b2 then 1003 * 1003 else 0) +
      (if b3 then 999 * 999 else 0) - (if b4 then 1009 * 1009 else 0) - (if b5 then 993 * 993 else 0) -
      (if b6 then 1015 * 1015 else 0) - (if b7 then 987 * 987 else 0) ≠ 0 := by
  decide

/-- **(P)**: for a proper nonempty `T ⊆ {1..8}`, `Σ_{a∈T} ε_a h_a² ≠ 0`. -/
theorem propP (f : Fin 8 → Bool) (h1 : ∃ b, f b = true) (h2 : ∃ b, f b = false) :
    mu (fun b => if f b then eps b else 0) ≠ 0 := by
  have e : mu (fun b => if f b then eps b else 0) =
      (if f 0 then (1017 * 1017 : ℤ) else 0) + (if f 1 then 985 * 985 else 0) +
      (if f 2 then 1003 * 1003 else 0) + (if f 3 then 999 * 999 else 0) - (if f 4 then 1009 * 1009 else 0) -
      (if f 5 then 993 * 993 else 0) - (if f 6 then 1015 * 1015 else 0) - (if f 7 then 987 * 987 else 0) := by
    simp only [mu, Fin.sum_univ_eight]
    cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> cases f 4 <;> cases f 5 <;> cases f 6 <;>
      cases f 7 <;> simp [eps, hh] <;> norm_num
  rw [e]
  apply propP_bool
  · obtain ⟨b, hb⟩ := h1
    fin_cases b <;> simp_all
  · obtain ⟨b, hb⟩ := h2
    fin_cases b <;> simp_all

/-! ### Indicator vectors -/

/-- `n_γ = 1_{S ∩ {ε = γ}}` (for a list of vertices of block `i`). -/
def nPl (i : Fin m) (S : List (Vx m)) (γ : ℤ) : Fin 8 → ℤ := fun b => if (i, b) ∈ S ∧ eps b = γ then 1 else 0

/-- `Σ_{a∈S} ε_a e_a`. -/
def dS (i : Fin m) (S : List (Vx m)) : Fin 8 → ℤ := fun b => if (i, b) ∈ S then eps b else 0

lemma nPl_sub (i : Fin m) (S : List (Vx m)) : nPl i S 1 - nPl i S (-1) = dS i S := by
  funext b; simp only [nPl, dS, Pi.sub_apply]
  rcases eps_sign b with e | e <;> by_cases h : (i, b) ∈ S <;> simp [e, h]

lemma sum_single_nodup (i : Fin m) (P : Vx m → Prop) [DecidablePred P] :
    ∀ S : List (Vx m), S.Nodup → (∀ a ∈ S, a.1 = i) →
      (S.map fun a => if P a then (Pi.single a.2 1 : Fin 8 → ℤ) else 0).sum =
        fun b => if (i, b) ∈ S ∧ P (i, b) then 1 else 0
  | [], _, _ => by funext b; simp
  | a :: S, hnd, hi => by
    rw [List.map_cons, List.sum_cons, sum_single_nodup i P S (List.nodup_cons.1 hnd).2
      (fun a' ha' => hi a' (List.mem_cons_of_mem _ ha'))]
    funext b
    have ha : a = (i, a.2) := Prod.ext (hi a List.mem_cons_self) rfl
    by_cases hb : b = a.2
    · subst hb
      have hnot : a ∉ S := (List.nodup_cons.1 hnd).1
      have hnot' : (i, a.2) ∉ S := by rw [← ha]; exact hnot
      rw [← ha]; by_cases hP : P a <;> simp [hP, hnot, hnot']
    · have hne : (i, b) ≠ a := fun e => hb (by rw [← e])
      by_cases hP : P a <;> simp [hP, Pi.single_apply, hb, hne]

/-! ### Star-shaped configurations: all `g_v ∈ H_i` -/

section Star
variable {c : Cfg m} {i : Fin m} {N : Vx m → Fin 8 → ℤ} (hg : ∀ v, c.g v = ofi i (N v))
include hg

lemma star_rel (p v : Vx m) : (c.g p)⁻¹ * c.g v = ofi i (N v - N p) := by
  rw [hg, hg, ofi_inv, ← ofi_add]; congr 1; abel

lemma star_s1 {p v : Vx m} (hp : p.1 = i) (hv : v.1 ≠ i) : View c p v (N v - N p) [] 0 := by
  refine ⟨red_nil, by simp, by simp, fun _ => by rw [hp]; exact hv, ?_⟩
  rw [star_rel hg, hp, ofi_zero]; simp

lemma star_s2 {p v : Vx m} (hp : p.1 ≠ i) (hv : v.1 = i) : View c p v 0 [] (N v - N p) := by
  refine ⟨red_nil, by simp, by simp, fun _ => by rw [hv]; exact Ne.symm hp, ?_⟩
  rw [star_rel hg, hv, ofi_zero]; simp

lemma star_s3 {p v : Vx m} (hpv : p.1 ≠ v.1) (hN : N v = N p) : View c p v 0 [] 0 := by
  refine ⟨red_nil, by simp, by simp, fun _ => Ne.symm hpv, ?_⟩
  rw [star_rel hg, hN, sub_self, ofi_zero, ofi_zero, ofi_zero]; simp

lemma star_s4 {p v : Vx m} (hp : p.1 ≠ i) (hv : v.1 ≠ i) (hN : N v ≠ N p) :
    View c p v 0 [(i, N v - N p)] 0 := by
  refine ⟨red_cons.2 ⟨sub_ne_zero.2 hN, by simp, red_nil⟩, by simp [Ne.symm hp], by simp [Ne.symm hv],
    by simp, ?_⟩
  rw [star_rel hg, ofi_zero, ofi_zero]; simp

lemma star_SL {p v : Vx m} (hpv : p.1 = v.1) (h : p.1 = i ∨ N v = N p) : SL c p v := by
  refine ⟨hpv, ?_⟩
  rcases h with h | h
  · refine ⟨N v - N p, ?_⟩
    rw [h, ← star_rel hg, mul_inv_cancel_left]
  · exact ⟨0, by rw [ofi_zero, mul_one, hg, hg, h]⟩

/-- Views from outside block `i` have arm `0`. -/
lemma star_arm0 {p v : Vx m} (hp : p.1 ≠ i) (hpv : ¬ SL c p v) : ∃ x h, View c p v 0 x h := by
  by_cases hv : v.1 = i
  · exact ⟨_, _, star_s2 hg hp hv⟩
  · by_cases hN : N v = N p
    · exact ⟨_, _, star_s3 hg (fun e => hpv (star_SL hg e (Or.inr hN))) hN⟩
    · exact ⟨_, _, star_s4 hg hp hv hN⟩

lemma star_I1 (hgood : ∀ p v, p.1 ≠ i → v.1 ≠ i → N v ≠ N p → Good (N v - N p)) : I1 c := by
  intro p v hpv
  by_cases hp : p.1 = i
  · by_cases hv : v.1 = i
    · exact absurd (star_SL hg (hp.trans hv.symm) (Or.inl hp)) hpv
    · exact ⟨_, _, _, star_s1 hg hp hv, by simp [GoodL]⟩
  · by_cases hv : v.1 = i
    · exact ⟨_, _, _, star_s2 hg hp hv, by simp [GoodL]⟩
    · by_cases hN : N v = N p
      · exact ⟨_, _, _, star_s3 hg (fun e => hpv (star_SL hg e (Or.inr hN))) hN, by simp [GoodL]⟩
      · refine ⟨_, _, _, star_s4 hg hp hv hN, ?_⟩
        intro s hs; simp at hs; subst hs; exact hgood p v hp hv hN

end Star

/-! ### The first move -/

variable (hA : PairHyp A L) (ho : IsOrient o) {V : ℤ} (hB : Big A L V)

/-- Hypotheses of a first move: `S` a proper nonempty duplicate-free list of vertices of block `q.1`. -/
structure FirstHyp (q : Vx m) (S : List (Vx m)) : Prop where
  ne : S ≠ []
  nd : S.Nodup
  blk : ∀ a ∈ S, a.1 = q.1
  proper : ∃ b, (q.1, b) ∉ S

lemma FirstHyp.good {q : Vx m} {S : List (Vx m)} (H : FirstHyp q S) :
    Good (dS q.1 S) ∧ mu (dS q.1 S) ≠ 0 := by
  have hμ : mu (dS q.1 S) ≠ 0 := by
    have := propP (fun b => decide ((q.1, b) ∈ S))
      (by obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil S H.ne
          exact ⟨a.2, by simp [show (q.1, a.2) = a from Prod.ext (H.blk a ha).symm rfl, ha]⟩)
      (by obtain ⟨b, hb⟩ := H.proper; exact ⟨b, by simp [hb]⟩)
    simpa [dS] using this
  refine ⟨⟨fun h0 => hμ (by rw [h0]; simp [mu]), ?_⟩, hμ⟩
  have hn1 : n1 (dS q.1 S) ≤ 8 := by
    unfold n1 dS
    calc ∑ b, |if (q.1, b) ∈ S then eps b else 0| ≤ ∑ _b : Fin 8, (1 : ℤ) :=
          Finset.sum_le_sum fun b _ => by split_ifs <;> simp [abs_eps]
      _ = 8 := by simp
  have := Int.one_le_abs hμ
  linarith

include hA ho

/-- The configuration after the first move. -/
lemma first_cfg {q : Vx m} {S : List (Vx m)} (H : FirstHyp q S) :
    (∀ v, (run A L o c0 S).s v = sgnS S v) ∧
    ∀ w, (run A L o c0 S).g w = ofi q.1 (if w.1 = q.1 then 0 else nPl q.1 S (o q.1 w.1 * eps w.2)) := by
  have hSq : ∀ a ∈ S, SL (c0 : Cfg m) q a := fun a ha =>
    ⟨(H.blk a ha).symm, 0, by simp [c0, ofi_zero]⟩
  obtain ⟨h1, h2⟩ := run_fire hA ho signOK_c0 S H.nd hSq
  refine ⟨fun v => by rw [h1]; simp [c0], fun w => ?_⟩
  rw [h2]
  have hg1 : ∀ w, (c0 : Cfg m).g w = 1 := fun _ => rfl
  simp only [hg1, inv_one, mul_one, one_mul]
  congr 1
  split_ifs with hw
  · exact nS_of_SL hA ho hSq ⟨hw.symm, 0, by simp [c0, ofi_zero]⟩
  · unfold nS
    rw [sum_single_nodup q.1 _ S H.nd H.blk]
    funext b
    have hP : P0 A L o (q.1, b) w = o q.1 w.1 * eps b * eps w.2 * Mv L (A q.1 w.1) b w.2 := by
      rw [show w = (w.1, w.2) from rfl, P0_apply, if_neg (Ne.symm hw)]
    simp only [nPl, mat_c0, hP]
    have hM : 0 < Mv L (A q.1 w.1) b w.2 := Mv_pos (hA.mod4 _ _ (Ne.symm hw)) (hA.pos _ _ (Ne.symm hw) _ _)
    have : (0 < o q.1 w.1 * eps b * eps w.2 * Mv L (A q.1 w.1) b w.2) ↔ eps b = o q.1 w.1 * eps w.2 := by
      rw [mul_pos_iff_of_pos_right hM]
      rcases (ho q.1 w.1 (Ne.symm hw)).2 with e | e <;> rcases eps_sign b with f | f <;>
        rcases eps_sign w.2 with g | g <;> simp [e, f, g]
    by_cases hb : (q.1, b) ∈ S <;> simp [hb, this]

omit hA ho in
lemma nPl_cases (i : Fin m) (S : List (Vx m)) {γ γ' : ℤ} (hγ : γ = 1 ∨ γ = -1) (hγ' : γ' = 1 ∨ γ' = -1) :
    (γ = γ' ∧ nPl i S γ - nPl i S γ' = 0) ∨
      (γ ≠ γ' ∧ nPl i S γ - nPl i S γ' = γ • dS i S) := by
  rcases hγ with rfl | rfl <;> rcases hγ' with rfl | rfl
  · simp
  · right; refine ⟨by norm_num, ?_⟩; rw [nPl_sub, one_smul]
  · right; refine ⟨by norm_num, ?_⟩; rw [← nPl_sub, neg_smul, one_smul, neg_sub]
  · simp

omit hA ho in
lemma mu_smul_sign {d : Fin 8 → ℤ} {γ : ℤ} : mu (γ • d) = γ * mu d := by
  simp [mu, Finset.mul_sum, mul_assoc]

/-- The data of the configuration after the first move. -/
def NF (o : Fin m → Fin m → ℤ) (q : Vx m) (S : List (Vx m)) (v : Vx m) : Fin 8 → ℤ :=
  if v.1 = q.1 then 0 else nPl q.1 S (o q.1 v.1 * eps v.2)

/-- `σ = sign Σ_{a∈S} ε_a h_a²`. -/
def sigma1 (q : Vx m) (S : List (Vx m)) : ℤ := Int.sign (mu (dS q.1 S))

include hB in
/-- **Theorem 5.1, first move.** -/
theorem einv_first {q : Vx m} {S : List (Vx m)} (H : FirstHyp q S) :
    EInv A L o (run A L o c0 S) q (sigma1 q S) := by
  obtain ⟨hs1, hg1⟩ := first_cfg hA ho H
  set c1 := run A L o c0 S
  set i := q.1
  have hg : ∀ v, c1.g v = ofi i (NF o q S v) := hg1
  have hgood := H.good
  have hγ : ∀ v : Vx m, v.1 ≠ i → o i v.1 * eps v.2 = 1 ∨ o i v.1 * eps v.2 = -1 := by
    intro v hv
    rcases (ho i v.1 (Ne.symm hv)).2 with e | e <;> rcases eps_sign v.2 with f | f <;> simp [e, f]
  have hNF : ∀ v : Vx m, v.1 ≠ i → NF o q S v = nPl i S (o i v.1 * eps v.2) := fun v hv => if_neg hv
  have hdiff : ∀ p v : Vx m, p.1 ≠ i → v.1 ≠ i →
      (o i v.1 * eps v.2 = o i p.1 * eps p.2 ∧ NF o q S v - NF o q S p = 0) ∨
      (o i v.1 * eps v.2 ≠ o i p.1 * eps p.2 ∧ NF o q S v - NF o q S p = (o i v.1 * eps v.2) • dS i S) := by
    intro p v hp hv
    rw [hNF v hv, hNF p hp]; exact nPl_cases i S (hγ v hv) (hγ p hp)
  have hsgn : SignOK c1 := fun v => by rw [hs1]; exact sgnS_sign S v
  have hS_i : ∀ v, v.1 ≠ i → v ∉ S := fun v hv h => hv (H.blk v h)
  have hSL_q : ∀ v, ¬ SL c1 q v → v.1 ≠ i := fun v hv e => hv (star_SL hg e.symm (Or.inl rfl))
  have hI1 : I1 c1 := by
    refine star_I1 hg fun p v hp hv hN => ?_
    rcases hdiff p v hp hv with ⟨-, h⟩ | ⟨-, h⟩
    · exact absurd (sub_eq_zero.1 h) hN
    · rw [h]
      rcases hγ v hv with e | e <;> rw [e]
      · rw [one_smul]; exact hgood.1
      · rw [neg_smul, one_smul]; exact good_neg hgood.1
  have hσ : sigma1 q S = 1 ∨ sigma1 q S = -1 := sign_cases hgood.2
  -- germs at the apex
  have hPhi : ∀ v : Vx m, v.1 ≠ i → Phi o i (Pi.single v 1) = o i v.1 * wv v.2 := by
    intro v hv
    rw [Phi_eq_lin, show v = (v.1, v.2) from rfl, lin_single, cPhi, if_neg hv]
  have hgerm : ∀ v : Vx m, v.1 ≠ i → germ A L o c1 q v = o i v.1 * eps v.2 := by
    intro v hv
    have hview := star_s1 hg (rfl : q.1 = i) hv
    rw [germ_view hA ho hB hsgn hview (by simp [GoodL]), hs1, sgnS, if_neg (hS_i v hv), one_mul, lp_nil,
      act_one, hPhi v hv, wv, Int.sign_mul, Int.sign_mul]
    have : Int.sign (hh v.2) = 1 := Int.sign_eq_one_of_pos (by have := hh_pos v.2; omega)
    rw [this, mul_one]
    rcases (ho i v.1 (Ne.symm hv)).2 with e | e <;> rcases eps_sign v.2 with f | f <;> simp [e, f]
  refine ⟨hsgn, hI1, ?_, ?_, ?_, hσ⟩
  · -- homogeneity
    intro a a' ha haa
    have hai := hSL_q a ha
    have ha'i : a'.1 ≠ i := haa.1 ▸ hai
    have hN : NF o q S a' = NF o q S a := by
      by_contra hN; exact View.not_SL (star_s4 hg hai ha'i hN) haa
    have hγe : o i a'.1 * eps a'.2 = o i a.1 * eps a.2 := by
      rcases hdiff a a' hai ha'i with ⟨h, -⟩ | ⟨-, h⟩
      · exact h
      · exfalso; rw [hN, sub_self] at h
        rcases hγ a' ha'i with e | e <;> rw [e] at h
        · exact hgood.1.1 (by simpa using h.symm)
        · exact hgood.1.1 (by simpa using h.symm)
    unfold rr; rw [hs1, hs1, sgnS, sgnS, if_neg (hS_i a hai), if_neg (hS_i a' ha'i), ← haa.1] at *
    rcases (ho i a.1 (Ne.symm hai)).2 with e | e <;> rw [e] at hγe <;> simp at hγe <;> simp [hγe]
  · -- Cond is vacuous: all outsiders are in arm `0`
    intro a ha y z hay haz hd
    have hai := hSL_q a ha
    obtain ⟨x, h, vy⟩ := star_arm0 hg hai hay
    obtain ⟨x', h', vz⟩ := star_arm0 hg hai haz
    exact absurd hd (not_diffArm vy vz)
  · -- the two-arm rule
    intro y z hy hz gy gz
    have hyi := hSL_q y hy; have hzi := hSL_q z hz
    rw [hgerm y hyi] at gy; rw [hgerm z hzi] at gz
    have vy := star_s1 hg (rfl : q.1 = i) hyi
    have vz := star_s1 hg (rfl : q.1 = i) hzi
    have hNq : NF o q S q = 0 := if_pos rfl
    rw [hNq, sub_zero] at vy vz
    have hd : NF o q S y - NF o q S z = sigma1 q S • dS i S := by
      rcases hdiff z y hzi hyi with ⟨h, -⟩ | ⟨-, h⟩
      · rw [gy, gz] at h; rcases hσ with e | e <;> rw [e] at h <;> norm_num at h
      · rw [h, gy]
    have hgd : Good (NF o q S y - NF o q S z) := by
      rw [hd]; rcases hσ with e | e <;> rw [e]
      · rw [one_smul]; exact hgood.1
      · rw [neg_smul, one_smul]; exact good_neg hgood.1
    have hp := cfg_pair hA ho hB hsgn vz vy (by simp [GoodL]) (by simp [GoodL]) hgd
    rw [hgerm z hzi, hgerm y hyi, gy, gz, hd, mu_smul_sign, Int.sign_mul] at hp
    have hσσ := sq_of_sign hσ
    have hss : Int.sign (sigma1 q S) = sigma1 q S := by rcases hσ with e | e <;> rw [e] <;> rfl
    have hμs : Int.sign (mu (dS i S)) = sigma1 q S := rfl
    rw [hss, hμs] at hp
    have : Int.sign (mat A L o c1 z y) = 1 := by
      rw [hp]; linear_combination (sigma1 q S * sigma1 q S + 1) * hσσ
    exact Int.sign_eq_one_iff_pos.1 this

include hB in
/-- After the first move two vertices of every other block are at different locations. -/
theorem first_sep {q : Vx m} {S : List (Vx m)} (H : FirstHyp q S) {j : Fin m} (hj : j ≠ q.1) :
    ¬ SL (run A L o c0 S) (j, 0) (j, 4) := by
  obtain ⟨-, hg1⟩ := first_cfg hA ho H
  have hg : ∀ v, (run A L o c0 S).g v = ofi q.1 (NF o q S v) := hg1
  have hN : NF o q S (j, 4) ≠ NF o q S (j, 0) := by
    intro e
    have e' : NF o q S (j, 4) - NF o q S (j, 0) = 0 := sub_eq_zero.2 e
    simp only [NF, if_neg hj] at e'
    have h1 : eps (4 : Fin 8) = -1 := rfl
    have h0 : eps (0 : Fin 8) = 1 := rfl
    rw [h1, h0] at e'
    rcases (ho q.1 j (Ne.symm hj)).2 with o1 | o1 <;> rw [o1] at e' <;> norm_num at e'
    · rw [← neg_sub, nPl_sub] at e'; exact H.good.1.1 (neg_eq_zero.1 e')
    · rw [nPl_sub] at e'; exact H.good.1.1 e'
  exact View.not_SL (star_s4 hg hj hj hN)

end IceComp
