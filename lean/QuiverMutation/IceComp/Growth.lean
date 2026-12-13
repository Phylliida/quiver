import QuiverMutation.IceComp.Compress

/-!
# Growth along escape sequences and the bounded search (`ICEC-PROOF.md` Theorem 5.1 (I4), growth, Cor. 6.2)

* `same_arm_num` / `same_arm_mat`: two outsiders in the same arm at a packet have a small mutual entry:
  `2|B_yz| < |B_py| |B_pz|` (Lemma 4.2, "same arm" part).
* `I4`: every non-apex vertex has outsiders with entries of both signs; preserved by the first move
  (`i4_first`) and by later moves (`i4_move`).
* `growth`: at every later move all entries grow weakly in absolute value and the arrow sum
  `asum = Σ_{v,w} |B_vw|` grows strictly.
* `ev_asum`: after an escape sequence of length `ℓ`, `ℓ ≤ 1 + asum`.
-/

namespace IceComp

open Tang Matrix QuiverMutation

variable {m : ℕ} {A : Matrix (Fin m) (Fin m) ℤ} {L V : ℤ} {o : Fin m → Fin m → ℤ}

lemma four_ev_lower (a : Fin 8) {φ ψ : ℤ} (hL : 0 ≤ L) (hψ : 50 * HH * |ψ| ≤ (2 * L + 1) * |φ|) :
    984 * (4 * L + 2) * |φ| ≤ |(4 * L + 2) * wv a * φ - ut a * ψ| := by
  have h1 : |(4 * L + 2) * wv a * φ| = (4 * L + 2) * |wv a| * |φ| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by omega : (0:ℤ) ≤ 4 * L + 2)]
  have h2 : |ut a * ψ| = |ψ| := by rw [abs_mul, abs_ut, one_mul]
  have h3 := abs_sub_abs_le_abs_sub ((4 * L + 2) * wv a * φ) (ut a * ψ)
  rw [h1, h2] at h3
  have hw := abs_wv_ge a
  have hφ : 0 ≤ |φ| := abs_nonneg φ
  have hψ0 : 0 ≤ |ψ| := abs_nonneg ψ
  have hH : (50 : ℤ) * HH ≥ 1 := by unfold HH; norm_num
  have h4 : |ψ| ≤ (2 * L + 1) * |φ| := by nlinarith
  have h5 : (4 * L + 2) * 985 * |φ| ≤ (4 * L + 2) * |wv a| * |φ| := by
    apply mul_le_mul_of_nonneg_right _ hφ
    exact mul_le_mul_of_nonneg_left hw (by omega)
  nlinarith

/-- **Lemma 4.2, same arm** (numerical form). -/
theorem same_arm_num (hA : PairHyp A L) (ho : IsOrient o) (hB : Big A L V) {ζ ζ' : Vec m} {τ τ' : Fin m}
    {κ κ' : ℤ} (hI : Inv A L o ζ τ κ) (hI' : Inv A L o ζ' τ' κ') {i : Fin m} (hi : i ≠ τ) (hi' : i ≠ τ')
    (a : Fin 8) :
    2 * |omega (P0 A L o) ζ ζ'| < |ev A L o i ζ a| * |ev A L o i ζ' a| := by
  obtain ⟨hκ, hn, hall⟩ := hI
  obtain ⟨hκ', hn', hall'⟩ := hI'
  obtain ⟨hφ, hψ⟩ := hall i hi
  obtain ⟨hφ', hψ'⟩ := hall' i hi'
  have hL := hB.big
  have hV : 0 ≤ V := le_trans (abs_nonneg _) (hB.bound i i)
  have hVL : V ≤ L := by nlinarith
  set φ := Phi o i ζ; set φ' := Phi o i ζ'
  have hW : |omega (P0 A L o) ζ ζ'| ≤ ((L + 1) * HH * HH + V) * norm1 ζ * norm1 ζ' := by
    have := abs_omega_le (P0 A L o) (abs_P0_le hA ho hB) ζ ζ'; simpa [norm1] using this
  have hpm : 0 ≤ (L + 1) * HH * HH + V := by unfold HH; nlinarith
  have hφ0 : 0 < |φ| := by omega
  have hφ0' : 0 < |φ'| := by omega
  have hnz : norm1 ζ ≤ CC * (2 * |φ|) := le_trans hn (mul_le_mul_of_nonneg_left hφ (by unfold CC; norm_num))
  have hnz' : norm1 ζ' ≤ CC * (2 * |φ'|) :=
    le_trans hn' (mul_le_mul_of_nonneg_left hφ' (by unfold CC; norm_num))
  have h0 : 0 ≤ norm1 ζ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h0' : 0 ≤ norm1 ζ' := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set Q := |φ| * |φ'|
  have hQ : 0 < Q := mul_pos hφ0 hφ0'
  have hW2 : |omega (P0 A L o) ζ ζ'| ≤ ((L + 1) * HH * HH + V) * (4 * CC * CC) * Q := by
    calc |omega (P0 A L o) ζ ζ'| ≤ ((L + 1) * HH * HH + V) * norm1 ζ * norm1 ζ' := hW
      _ ≤ ((L + 1) * HH * HH + V) * (CC * (2 * |φ|)) * (CC * (2 * |φ'|)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hnz hpm) hnz' h0'
          exact mul_nonneg hpm (by unfold CC; positivity)
      _ = ((L + 1) * HH * HH + V) * (4 * CC * CC) * Q := by ring
  have he := four_ev_lower a (by omega) hψ
  have he' := four_ev_lower a (by omega) hψ'
  rw [← four_ev o hA i ζ a, abs_mul] at he
  rw [← four_ev o hA i ζ' a, abs_mul] at he'
  set e := |ev A L o i ζ a|; set e' := |ev A L o i ζ' a|
  norm_num at he he'
  have hK : 0 < 984 * (4 * L + 2) := by omega
  have hee : 984 * (4 * L + 2) * |φ| * (984 * (4 * L + 2) * |φ'|) ≤ 4 * e * (4 * e') :=
    mul_le_mul he he' (by positivity) (by positivity)
  have hnum : 32 * (((L + 1) * HH * HH + V) * (4 * CC * CC)) < (984 * (4 * L + 2)) ^ 2 := by
    unfold HH CC; nlinarith
  have : 32 * |omega (P0 A L o) ζ ζ'| < 16 * (e * e') := by
    calc 32 * |omega (P0 A L o) ζ ζ'| ≤ 32 * (((L + 1) * HH * HH + V) * (4 * CC * CC) * Q) := by linarith
      _ = 32 * (((L + 1) * HH * HH + V) * (4 * CC * CC)) * Q := by ring
      _ < (984 * (4 * L + 2)) ^ 2 * Q := by nlinarith
      _ = 984 * (4 * L + 2) * |φ| * (984 * (4 * L + 2) * |φ'|) := by ring
      _ ≤ 4 * e * (4 * e') := hee
      _ = 16 * (e * e') := by ring
  linarith

lemma abs_s {c : Cfg m} (hs : SignOK c) (v : Vx m) : |c.s v| = 1 := by
  rcases hs v with e | e <;> simp [e]

lemma View.shift' {c : Cfg m} {p p' v : Vx m} {n x h} (hv : View c p v n x h) (e : p.1 = p'.1)
    {d : Fin 8 → ℤ} (hd : c.g p' = c.g p * ofi p.1 d) : View c p' v (n - d) x h := by
  obtain ⟨hr, hf, hl, hn, he⟩ := hv
  refine ⟨hr, e ▸ hf, hl, e ▸ hn, ?_⟩
  rw [hd, ← e]
  have : (c.g p * ofi p.1 d)⁻¹ * c.g v = (ofi p.1 d)⁻¹ * ((c.g p)⁻¹ * c.g v) := by group
  rw [this, he, ofi_inv, sub_eq_add_neg, ofi_add, ofi_comm p.1 n (-d)]; group

section SameArm
variable (hA : PairHyp A L) (ho : IsOrient o) (hB : Big A L V)
include hA ho hB

/-- **Lemma 4.2, same arm** (configuration form). -/
theorem same_arm_mat {c : Cfg m} (hs : SignOK c) {p y z : Vx m} {n x h x' h'}
    (hy : View c p y n x h) (hz : View c p z n x' h') (gx : GoodL x) (gx' : GoodL x') :
    2 * |mat A L o c y z| < |mat A L o c p y| * |mat A L o c p z| := by
  obtain ⟨hne, κ, hI⟩ := inv_of_vw hA ho hB hy gx y.2
  obtain ⟨hne', κ', hI'⟩ := inv_of_vw hA ho hB hz gx' z.2
  have key := same_arm_num hA ho hB hI hI' hne hne' p.2
  have e : mat A L o c y z = c.s y * c.s z * omega (P0 A L o) (act A L o (lp x) (Pi.single y 1))
      (act A L o (lp x') (Pi.single z 1)) := by
    show omega (P0 A L o) (vec A L o c y) (vec A L o c z) = _
    rw [vec_of_view A L o hy, vec_of_view A L o hz, omega_smul_left, omega_smul_right, omega_act hA ho,
      omega_tv hA ho]
    ring
  rw [e, mat_view hA ho hy, mat_view hA ho hz]
  simp only [abs_mul, abs_s hs, one_mul]
  linarith

end SameArm

/-! ### (I4) -/

lemma pos_of_sign {x y : ℤ} (h : Int.sign x = Int.sign y) (hy : 0 < y) : 0 < x := by
  rw [Int.sign_eq_one_of_pos hy] at h; exact Int.sign_eq_one_iff_pos.1 h

lemma neg_of_sign {x y : ℤ} (h : Int.sign x = Int.sign y) (hy : y < 0) : x < 0 := by
  rw [Int.sign_eq_neg_one_of_neg hy] at h; exact Int.sign_eq_neg_one_iff_neg.1 h

lemma le_sum_of_nonneg {l : List ℤ} (h : ∀ x ∈ l, 0 ≤ x) {y : ℤ} (hy : y ∈ l) : y ≤ l.sum := by
  induction l with
  | nil => simp at hy
  | cons a l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.1 hy with rfl | hy
    · have : 0 ≤ l.sum := List.sum_nonneg fun x hx => h x (List.mem_cons_of_mem _ hx)
      linarith
    · have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) hy
      linarith [h a (List.mem_cons_self)]

lemma sum_map_neg' {β : Type*} (S : List β) (f : β → ℤ) : (S.map fun k => -f k).sum = -(S.map f).sum := by
  induction S with
  | nil => simp
  | cons a S ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma corr_nn {x y : ℤ} (hx : x < 0) (hy : y < 0) : corr x y = -(x * y) := by
  simp only [corr, pos]
  rw [max_eq_right hx.le, max_eq_right hy.le, max_eq_left (by linarith : (0:ℤ) ≤ -x),
    max_eq_left (by linarith : (0:ℤ) ≤ -y)]
  ring

lemma corr_zero_of {x y : ℤ} (h : x = 0 ∨ y = 0 ∨ (0 < x ∧ y < 0) ∨ (x < 0 ∧ 0 < y)) : corr x y = 0 := by
  simp only [corr, pos]
  rcases h with rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp
  · simp
  · rw [max_eq_left h1.le, max_eq_right h2.le, max_eq_right (by linarith : -x ≤ 0)]; ring
  · rw [max_eq_right h1.le, max_eq_left h2.le, max_eq_right (by linarith : -y ≤ 0)]; ring


variable (A L o) in
/-- (I4): every vertex off the apex packet has entries of both signs. -/
def I4 (c : Cfg m) (ap : Vx m) : Prop :=
  ∀ a, ¬ SL c ap a → (∃ y, 0 < mat A L o c a y) ∧ (∃ z, mat A L o c a z < 0)

section Move
variable (hA : PairHyp A L) (ho : IsOrient o) (hB : Big A L V)
variable {c : Cfg m} {ap : Vx m} {ρ₀ : ℤ} {q : Vx m} {S : List (Vx m)}
include hA ho hB

/-- The entries after a packet move. -/
lemma MoveHyp.mat' (H : MoveHyp A L o c ap ρ₀ q S) (v w : Vx m) :
    mat A L o (run A L o c S) v w = if v ∈ S ∨ w ∈ S then -mat A L o c v w
      else mat A L o c v w + (S.map fun k => corr (mat A L o c v k) (mat A L o c k w)).sum := by
  rw [(mat_run hA ho S H.inv.sgn).2]
  convert gmutateSeq_indep S _ H.nd
    (fun a ha b hb => mat_eq_zero_of_SL hA ho ((H.res a ha).symm.trans (H.res b hb))) v w using 2

/-- Residents of the fired packet see outsiders with the sign of `q`. -/
lemma MoveHyp.sign_k (H : MoveHyp A L o c ap ρ₀ q S) {k : Vx m} (hk : k ∈ S) {a : Vx m}
    (ha : ¬ SL c q a) : Int.sign (mat A L o c k a) = Int.sign (mat A L o c q a) := by
  have h := psl hA ho hB H.inv.sgn H.inv.i1 (H.res k hk) ha
  rw [H.hom_S k hk] at h
  rcases rr_sign H.inv.sgn q with e | e <;> rw [e] at h <;> linarith

/-- **(I4) at a later move.** -/
theorem MoveHyp.i4 (H : MoveHyp A L o c ap ρ₀ q S) (h4 : I4 A L o c ap) : I4 A L o (run A L o c S) q := by
  intro a ha
  have ha' : ¬ SL c q a := fun e => ha ((H.SL_q hA ho hB a).2 e)
  obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil S H.ne
  have haS : a ∉ S := fun h => ha' (H.res a h)
  have hka : mat A L o (run A L o c S) a k = mat A L o c k a := by
    rw [mat_swap hA ho, H.mat' hA ho hB, if_pos (Or.inl hk), neg_neg]
  have hsk := H.sign_k hA ho hB hk ha'
  obtain ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ := h4 q H.off
  have hy' : ¬ SL c q y := fun e => by rw [mat_eq_zero_of_SL hA ho e] at hy; exact lt_irrefl _ hy
  have hz' : ¬ SL c q z := fun e => by rw [mat_eq_zero_of_SL hA ho e] at hz; exact lt_irrefl _ hz
  rcases tri hA ho hB H.inv.sgn H.inv.i1 q a with h | h | h
  · exact absurd h ha'
  · refine ⟨⟨k, by rw [hka]; exact pos_of_sign hsk h.2⟩, ⟨z, ?_⟩⟩
    have := H.apex' hA ho hB h ⟨hz', hz⟩
    rw [mat_swap hA ho]; linarith
  · refine ⟨⟨y, ?_⟩, ⟨k, by rw [hka]; exact neg_of_sign hsk h.2⟩⟩
    exact H.apex' hA ho hB ⟨hy', hy⟩ h

/-- A mover `v` and a stayer `w`: the entry strictly grows in absolute value (and decreases). -/
lemma MoveHyp.grow_ms (H : MoveHyp A L o c ap ρ₀ q S) {v w : Vx m} (hv : IsMv A L o c q v)
    (hw : IsSt A L o c q w) :
    |mat A L o c v w| < |mat A L o (run A L o c S) v w| := by
  have hvS : v ∉ S := fun h => hv.1 (H.res v h)
  have hwS : w ∉ S := fun h => hw.1 (H.res w h)
  rw [H.mat' hA ho hB, if_neg (by tauto)]
  -- every correction term is `−|B_vk| |B_kw| < 0`
  have hterm : ∀ k ∈ S, corr (mat A L o c v k) (mat A L o c k w) =
      -(|mat A L o c k v| * |mat A L o c k w|) := by
    intro k hk
    have h1 : 0 < mat A L o c k v := pos_of_sign (H.sign_k hA ho hB hk hv.1) hv.2
    have h2 : mat A L o c k w < 0 := neg_of_sign (H.sign_k hA ho hB hk hw.1) hw.2
    rw [mat_swap hA ho c k v, corr_nn (by linarith) h2, abs_of_pos h1, abs_of_neg h2]
    ring
  rw [List.map_congr_left hterm, sum_map_neg']
  obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil S H.ne
  set D := (S.map fun k => |mat A L o c k v| * |mat A L o c k w|).sum
  have hD : |mat A L o c k v| * |mat A L o c k w| ≤ D :=
    le_sum_of_nonneg (fun x hx => by
      obtain ⟨k', -, rfl⟩ := List.mem_map.1 hx
      exact mul_nonneg (abs_nonneg _) (abs_nonneg _)) (List.mem_map_of_mem hk)
  have hkv : 0 < |mat A L o c k v| := abs_pos.2 (ne_of_gt (pos_of_sign (H.sign_k hA ho hB hk hv.1) hv.2))
  have hkw : 0 < |mat A L o c k w| := abs_pos.2 (ne_of_lt (neg_of_sign (H.sign_k hA ho hB hk hw.1) hw.2))
  have hP : 0 < |mat A L o c k v| * |mat A L o c k w| := mul_pos hkv hkw
  rcases le_or_gt (mat A L o c v w) 0 with hle | hgt
  · rw [abs_of_nonpos hle, abs_of_neg (by linarith)]; linarith
  · -- same arm: otherwise `Cond(q)` makes the entry negative
    have hsame : 2 * |mat A L o c v w| < |mat A L o c k v| * |mat A L o c k w| := by
      obtain ⟨n, x, h, vv, gv⟩ := H.inv.i1 q v hv.1
      obtain ⟨n', x', h', vw, gw⟩ := H.inv.i1 q w hw.1
      by_cases hn : n = n'
      · subst hn
        obtain ⟨e, d, hd⟩ := H.res k hk
        exact same_arm_mat hA ho hB H.inv.sgn (vv.shift' e hd) (vw.shift' e hd) gv gw
      · exfalso
        have hc := H.inv.cond q H.off v w hv.1 hw.1 ⟨n, x, h, n', x', h', vv, vw, hn⟩ hv.2
          (by rw [mat_swap hA ho]; linarith [hw.2])
        rw [mat_swap hA ho] at hc; linarith
    rw [abs_of_pos hgt] at hsame ⊢
    rw [abs_of_neg (by linarith)]; linarith

/-- At a later move no entry shrinks in absolute value. -/
lemma MoveHyp.abs_le (H : MoveHyp A L o c ap ρ₀ q S) (v w : Vx m) :
    |mat A L o c v w| ≤ |mat A L o (run A L o c S) v w| := by
  by_cases hS : v ∈ S ∨ w ∈ S
  · rw [H.mat' hA ho hB, if_pos hS, abs_neg]
  have hvS : v ∉ S := fun h => hS (Or.inl h)
  have hwS : w ∉ S := fun h => hS (Or.inr h)
  have hzero : (∀ k ∈ S, corr (mat A L o c v k) (mat A L o c k w) = 0) →
      |mat A L o c v w| ≤ |mat A L o (run A L o c S) v w| := by
    intro h0
    rw [H.mat' hA ho hB, if_neg hS, List.map_congr_left h0]
    simp
  have T := tri hA ho hB H.inv.sgn H.inv.i1 q
  rcases T v with hv | hv | hv
  · exact hzero fun k hk => corr_zero_of (Or.inl (mat_eq_zero_of_SL hA ho ((hv.symm.trans (H.res k hk)))))
  · rcases T w with hw | hw | hw
    · exact hzero fun k hk => corr_zero_of (Or.inr (Or.inl (mat_eq_zero_of_SL hA ho ((H.res k hk).symm.trans hw))))
    · refine hzero fun k hk => corr_zero_of (Or.inr (Or.inr (Or.inr ⟨?_, pos_of_sign (H.sign_k hA ho hB hk hw.1) hw.2⟩)))
      rw [mat_swap hA ho]; linarith [pos_of_sign (H.sign_k hA ho hB hk hv.1) hv.2]
    · exact (H.grow_ms hA ho hB hv hw).le
  · rcases T w with hw | hw | hw
    · exact hzero fun k hk => corr_zero_of (Or.inr (Or.inl (mat_eq_zero_of_SL hA ho ((H.res k hk).symm.trans hw))))
    · have := (H.grow_ms hA ho hB hw hv).le
      rwa [mat_swap hA ho c w v, mat_swap hA ho (run A L o c S) w v, abs_neg, abs_neg]
    · refine hzero fun k hk => corr_zero_of (Or.inr (Or.inr (Or.inl ⟨?_, neg_of_sign (H.sign_k hA ho hB hk hw.1) hw.2⟩)))
      rw [mat_swap hA ho]; linarith [neg_of_sign (H.sign_k hA ho hB hk hv.1) hv.2]

end Move

/-- The arrow sum of a principal matrix. -/
def asum (M : Matrix (Vx m) (Vx m) ℤ) : ℤ := ∑ v, ∑ w, |M v w|

/-- **Growth**: the arrow sum strictly increases at every later move. -/
theorem MoveHyp.growth (hA : PairHyp A L) (ho : IsOrient o) (hB : Big A L V) {c : Cfg m} {ap : Vx m}
    {ρ₀ : ℤ} {q : Vx m} {S : List (Vx m)} (H : MoveHyp A L o c ap ρ₀ q S) (h4 : I4 A L o c ap) :
    asum (mat A L o c) < asum (mat A L o (run A L o c S)) := by
  obtain ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ := h4 q H.off
  have hy' : ¬ SL c q y := fun e => by rw [mat_eq_zero_of_SL hA ho e] at hy; exact lt_irrefl _ hy
  have hz' : ¬ SL c q z := fun e => by rw [mat_eq_zero_of_SL hA ho e] at hz; exact lt_irrefl _ hz
  unfold asum
  apply Finset.sum_lt_sum
  · intro v _
    exact Finset.sum_le_sum fun w _ => H.abs_le hA ho hB v w
  · refine ⟨y, Finset.mem_univ _, Finset.sum_lt_sum (fun w _ => H.abs_le hA ho hB y w) ⟨z, Finset.mem_univ _, ?_⟩⟩
    exact H.grow_ms hA ho hB ⟨hy', hy⟩ ⟨hz', hz⟩

lemma asum_nonneg (M : Matrix (Vx m) (Vx m) ℤ) : 0 ≤ asum M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-! ### (I4) after the first move -/

section First
variable (hA : PairHyp A L) (ho : IsOrient o) (hB : Big A L V)
include hA ho hB

lemma first_germ {q : Vx m} {S : List (Vx m)} (H : FirstHyp q S) {v : Vx m} (hv : v.1 ≠ q.1) :
    germ A L o (run A L o c0 S) q v = o q.1 v.1 * eps v.2 := by
  obtain ⟨hs1, hg1⟩ := first_cfg hA ho H
  have hg : ∀ v, (run A L o c0 S).g v = ofi q.1 (NF o q S v) := hg1
  have hsgn : SignOK (run A L o c0 S) := fun v => by rw [hs1]; exact sgnS_sign S v
  have hS : v ∉ S := fun h => hv (H.blk v h)
  have hview := star_s1 hg (rfl : q.1 = q.1) hv
  have hPhi : Phi o q.1 (Pi.single v 1) = o q.1 v.1 * wv v.2 := by
    rw [Phi_eq_lin, show v = (v.1, v.2) from rfl, lin_single, cPhi, if_neg hv]
  rw [germ_view hA ho hB hsgn hview (by simp [GoodL]), hs1, sgnS, if_neg hS, one_mul, lp_nil,
    act_one, hPhi, wv, Int.sign_mul, Int.sign_mul]
  have : Int.sign (hh v.2) = 1 := Int.sign_eq_one_of_pos (by have := hh_pos v.2; omega)
  rw [this, mul_one]
  rcases (ho q.1 v.1 (Ne.symm hv)).2 with e | e <;> rcases eps_sign v.2 with f | f <;> simp [e, f]

omit hB in
/-- After the first move some resident of the fired block has `r = −σ` (`ICEC-PROOF.md` §5, (I4)). -/
lemma first_res {q : Vx m} {S : List (Vx m)} (H : FirstHyp q S) :
    ∃ k : Vx m, k.1 = q.1 ∧ rr (run A L o c0 S) k = -sigma1 q S := by
  obtain ⟨hs1, -⟩ := first_cfg hA ho H
  by_contra hcon
  push_neg at hcon
  have hσ : sigma1 q S = 1 ∨ sigma1 q S = -1 := sign_cases H.good.2
  have hr : ∀ b : Fin 8, (if (q.1, b) ∈ S then -1 else 1) * eps b = sigma1 q S := by
    intro b
    have h1 := hcon (q.1, b) rfl
    have h2 : rr (run A L o c0 S) (q.1, b) = (if (q.1, b) ∈ S then -1 else 1) * eps b := by
      unfold rr; rw [hs1, sgnS]
    rw [h2] at h1
    have h3 : (if (q.1, b) ∈ S then (-1 : ℤ) else 1) * eps b = 1 ∨
        (if (q.1, b) ∈ S then (-1 : ℤ) else 1) * eps b = -1 := by
      split_ifs <;> rcases eps_sign b with f | f <;> simp [f]
    rcases hσ with e | e <;> rcases h3 with g | g <;> rw [e] at h1 ⊢ <;> rw [g] at h1 ⊢ <;> simp_all
  have hd : dS q.1 S = fun b => if eps b = -sigma1 q S then eps b else 0 := by
    funext b
    have := hr b
    unfold dS
    by_cases hb : (q.1, b) ∈ S
    · rw [if_pos hb] at this ⊢; rw [if_pos (by linarith)]
    · rw [if_neg hb] at this ⊢
      rw [if_neg]
      intro e; rcases hσ with f | f <;> rw [f] at e this <;> linarith
  have hs : sigma1 q S = Int.sign (mu (dS q.1 S)) := rfl
  rw [hd] at hs
  rcases hσ with e | e <;> rw [e] at hs <;> simp [mu, Fin.sum_univ_eight, eps, hh] at hs <;> revert hs <;> decide

/-- **(I4) after the first move.** -/
theorem i4_first {q : Vx m} {S : List (Vx m)} (H : FirstHyp q S) : I4 A L o (run A L o c0 S) q := by
  have hE := einv_first hA ho hB H
  obtain ⟨-, hg1⟩ := first_cfg hA ho H
  have hg : ∀ v, (run A L o c0 S).g v = ofi q.1 (NF o q S v) := hg1
  obtain ⟨k, hk1, hkr⟩ := first_res hA ho H
  have hqk : SL (run A L o c0 S) q k := star_SL hg hk1.symm (Or.inl rfl)
  have hσ : sigma1 q S = 1 ∨ sigma1 q S = -1 := sign_cases H.good.2
  intro a ha
  have hai : a.1 ≠ q.1 := fun e => ha (star_SL hg e.symm (Or.inl rfl))
  set z : Vx m := (a.1, if eps a.2 = 1 then 4 else 0)
  have hz : ¬ SL (run A L o c0 S) q z := fun e => hai e.1.symm
  have gz : germ A L o (run A L o c0 S) q z = -germ A L o (run A L o c0 S) q a := by
    rw [first_germ hA ho hB H hai, first_germ hA ho hB H (show z.1 ≠ q.1 from hai)]
    show o q.1 a.1 * eps (if eps a.2 = 1 then 4 else 0) = _
    rcases eps_sign a.2 with f | f
    · rw [if_pos f, f, show eps 4 = -1 from rfl]; ring
    · rw [if_neg (by rw [f]; norm_num), f]; simp [eps]
  have hpsl := psl hA ho hB hE.sgn hE.i1 hqk ha
  have hga : germ A L o (run A L o c0 S) q a = Int.sign (mat A L o (run A L o c0 S) k a) * -sigma1 q S := by
    rw [germ, hpsl, hkr]
  have hgs : germ A L o (run A L o c0 S) q a = 1 ∨ germ A L o (run A L o c0 S) q a = -1 := by
    rw [first_germ hA ho hB H hai]
    rcases (ho q.1 a.1 (Ne.symm hai)).2 with e | e <;> rcases eps_sign a.2 with f | f <;> simp [e, f]
  have hcase : germ A L o (run A L o c0 S) q a = sigma1 q S ∨
      germ A L o (run A L o c0 S) q a = -sigma1 q S := by
    rcases hgs with g | g <;> rcases hσ with e | e <;> rw [g, e] <;> norm_num
  rcases hcase with g | g
  · have hs : Int.sign (mat A L o (run A L o c0 S) k a) = -1 := by
      rw [g] at hga; rcases hσ with e | e <;> rw [e] at hga <;> linarith
    refine ⟨⟨k, ?_⟩, ⟨z, ?_⟩⟩
    · rw [mat_swap hA ho]; linarith [Int.sign_eq_neg_one_iff_neg.1 hs]
    · have := hE.apex a z ha hz g (by rw [gz, g])
      rw [mat_swap hA ho]; linarith
  · have hs : Int.sign (mat A L o (run A L o c0 S) k a) = 1 := by
      rw [g] at hga; rcases hσ with e | e <;> rw [e] at hga <;> linarith
    refine ⟨⟨z, ?_⟩, ⟨k, ?_⟩⟩
    · exact hE.apex z a hz ha (by rw [gz, g, neg_neg]) g
    · rw [mat_swap hA ho]; linarith [Int.sign_eq_one_iff_pos.1 hs]

end First

/-! ### Along escape sequences -/

section Chain
variable (hA : PairHyp A L) (ho : IsOrient o) (hB : Big A L V)
include hA ho hB

/-- (I4) holds after every escape sequence (apex = the last packet). -/
theorem ev_i4 : ∀ (E : List (Mov m)) (q : Vx m) (S : List (Vx m)), Ev A L o ((q, S) :: E) →
    I4 A L o (cfgE A L o ((q, S) :: E)) q
  | [], q, S, h => i4_first hA ho hB h
  | (q', S') :: E, q, S, h => by
    obtain ⟨hE, hq, hne, hnd, hres⟩ := h
    obtain ⟨ρ₀, hI⟩ := ev_inv hA ho hB E q' S' hE
    exact MoveHyp.i4 hA ho hB ⟨hI, hq, hne, hnd, hres⟩ (ev_i4 E q' S' hE)

/-- **Growth along escape sequences**: `ℓ − 1 ≤` the arrow sum after `ℓ` moves. -/
theorem ev_asum : ∀ (E : List (Mov m)) (q : Vx m) (S : List (Vx m)), Ev A L o ((q, S) :: E) →
    (E.length : ℤ) ≤ asum (mat A L o (cfgE A L o ((q, S) :: E)))
  | [], q, S, _ => by simpa using asum_nonneg _
  | (q', S') :: E, q, S, h => by
    obtain ⟨hE, hq, hne, hnd, hres⟩ := h
    obtain ⟨ρ₀, hI⟩ := ev_inv hA ho hB E q' S' hE
    have hg := MoveHyp.growth hA ho hB ⟨hI, hq, hne, hnd, hres⟩ (ev_i4 hA ho hB E q' S' hE)
    have ih := ev_asum E q' S' hE
    show _ ≤ asum (mat A L o (run A L o (cfgE A L o ((q', S') :: E)) S))
    push_cast [List.length_cons]; linarith

end Chain

lemma len_le_8 {S : List (Vx m)} (hnd : S.Nodup) {i : Fin m} (h : ∀ a ∈ S, a.1 = i) : S.length ≤ 8 := by
  have hinj : (S.map Prod.snd).Nodup :=
    hnd.map_on fun a ha b hb e => Prod.ext ((h a ha).trans (h b hb).symm) e
  have := hinj.length_le_card
  simpa using this

theorem ev_flat_len : ∀ E : List (Mov m), Ev A L o E → (flatE E).length ≤ 8 * E.length
  | [], h => h.elim
  | [(q, S)], h => by
    have := len_le_8 h.nd h.blk
    simp only [flatE, List.nil_append, List.length_cons, List.length_nil]; omega
  | (q, S) :: (q', S') :: E, h => by
    obtain ⟨hE, -, -, hnd, hres⟩ := h
    have ih := ev_flat_len ((q', S') :: E) hE
    have := len_le_8 hnd (fun a ha => (hres a ha).1.symm)
    rw [flatE, List.length_append]
    simp only [List.length_cons] at ih ⊢
    omega

/-- **Corollary 6.2 (bounded search)**, index form: every matrix in the ice orbit of a base matrix is
carried to a whole-block image of it by a word of length `≤ 8 (1 + asum)`. -/
theorem search_bound (hA : PairHyp A L) (ho : IsOrient o) (hB : Big A L V) (x : Fin m → ℤ)
    (ks : List (Vx m)) :
    ∃ w : List (Vx m), (w.length : ℤ) ≤ 8 * (1 + asum (prin (gmutateSeq (ks.map some) (baseM A L o x)))) ∧
      ∃ β : List (Fin m), gmutateSeq (w.map some) (gmutateSeq (ks.map some) (baseM A L o x)) =
        gmutateSeq (bw β) (baseM A L o x) := by
  obtain ⟨β, E, hEq, hE⟩ := compress hA ho hB x ks
  set o' := (bst A (o, x) β).1
  set x' := (bst A (o, x) β).2
  have ho' : IsOrient o' := bst_orient A β (o, x) ho
  have hX : gmutateSeq (bw β) (baseM A L o x) = baseM A L o' x' := bw_base hA β (o, x) ho
  refine ⟨(flatE E).reverse, ?_, β, ?_⟩
  · have h0 := asum_nonneg (prin (gmutateSeq (ks.map some) (baseM A L o x)))
    rcases hE with rfl | hE
    · simp [flatE]; linarith
    · obtain ⟨⟨q, S⟩, E', rfl⟩ : ∃ a E', E = a :: E' := by
        cases E with
        | nil => exact hE.elim
        | cons a E' => exact ⟨a, E', rfl⟩
      have h1 := ev_asum hA ho' hB E' q S hE
      have h2 := ev_flat_len ((q, S) :: E') hE
      rw [hEq, hX, prin_flat hA ho' x'] at *
      rw [List.length_reverse]
      push_cast [List.length_cons] at h2 h1 ⊢
      have h2' : ((flatE ((q, S) :: E')).length : ℤ) ≤ 8 * ((E'.length : ℤ) + 1) := by exact_mod_cast h2
      linarith
  · rw [hEq, List.map_reverse, gmutateSeq_reverse]

end IceComp
