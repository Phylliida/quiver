import QuiverMutation.IceComp.Fire

/-!
# The escape theorem: the inductive step (`ICEC-PROOF.md` Theorem 5.1, "later move")

`EInv c ap ρ₀` collects (I1), (I2) homogeneity off the apex, (I3) `Cond` off the apex and the (uniform)
apex condition (I5): for outsiders `y, z` of the apex with germs `ρ₀`, `−ρ₀`, `B_zy > 0`.
`einv_move`: firing a nonempty set `S` of residents of a non-apex packet `q` preserves the invariant, with
new apex `q` and value `ρ₀' = r_q`. Movers `IsMv` (`B_qw > 0`), stayers `IsSt` (`B_qw < 0`).
-/

namespace IceComp

open Tang Matrix QuiverMutation

variable {m : ℕ} {A : Matrix (Fin m) (Fin m) ℤ} {L : ℤ} {o : Fin m → Fin m → ℤ}

/-- `y, z` lie in different arms at the packet of `a`. -/
def DiffArm (c : Cfg m) (a y z : Vx m) : Prop :=
  ∃ n x h n' x' h', View c a y n x h ∧ View c a z n' x' h' ∧ n ≠ n'

variable (A L o)

/-- Cond at the packet of `a` (`ICEC-PROOF.md` (I3)). -/
def Cond (c : Cfg m) (a : Vx m) : Prop :=
  ∀ y z, ¬ SL c a y → ¬ SL c a z → DiffArm c a y z → 0 < mat A L o c a y → 0 < mat A L o c z a →
    0 < mat A L o c z y

/-- The invariant of Theorem 5.1 (without (I4)): apex packet of `ap`, apex value `ρ₀`. -/
structure EInv (c : Cfg m) (ap : Vx m) (ρ₀ : ℤ) : Prop where
  sgn : SignOK c
  i1 : I1 c
  hom : ∀ a a', ¬ SL c ap a → SL c a a' → rr c a = rr c a'
  cond : ∀ a, ¬ SL c ap a → Cond A L o c a
  apex : ∀ y z, ¬ SL c ap y → ¬ SL c ap z → germ A L o c ap y = ρ₀ → germ A L o c ap z = -ρ₀ →
    0 < mat A L o c z y
  rho : ρ₀ = 1 ∨ ρ₀ = -1

/-- A packet move at the packet of `q` (not the apex), firing the residents `S`. -/
structure MoveHyp (c : Cfg m) (ap : Vx m) (ρ₀ : ℤ) (q : Vx m) (S : List (Vx m)) : Prop where
  inv : EInv A L o c ap ρ₀
  off : ¬ SL c ap q
  ne : S ≠ []
  nd : S.Nodup
  res : ∀ a ∈ S, SL c q a

/-- Movers of the packet of `q`. -/
def IsMv (c : Cfg m) (q w : Vx m) : Prop := ¬ SL c q w ∧ 0 < mat A L o c q w

/-- Stayers of the packet of `q`. -/
def IsSt (c : Cfg m) (q w : Vx m) : Prop := ¬ SL c q w ∧ mat A L o c q w < 0

variable {A L o}

lemma View.of_SL {c : Cfg m} {a y z : Vx m} {n x h} (hv : View c a y n x h) (hyz : SL c y z) :
    ∃ h', View c a z n x h' := by
  obtain ⟨e, d, hd⟩ := hyz
  obtain ⟨hr, hf, hl, hn, he⟩ := hv
  refine ⟨h + d, hr, hf, e ▸ hl, e ▸ hn, ?_⟩
  rw [hd, ← mul_assoc, he, ← e, ofi_add]; group

lemma not_diffArm {c : Cfg m} {a y z : Vx m} {N : Fin 8 → ℤ} {x x' h h'} (hy : View c a y N x h)
    (hz : View c a z N x' h') : ¬ DiffArm c a y z := by
  rintro ⟨n, x1, h1, n', x1', h1', hy1, hz1, hne⟩
  exact hne ((vw_unique hy1 hy).1.trans (vw_unique hz1 hz).1.symm)

lemma not_diffArm_of_SL {c : Cfg m} {a y z : Vx m} (hyz : SL c y z) : ¬ DiffArm c a y z := by
  rintro ⟨n, x, h, n', x', h', hy, hz, hne⟩
  obtain ⟨h'', hz'⟩ := hy.of_SL hyz
  exact hne (vw_unique hz' hz).1

lemma rr_sign {c : Cfg m} (hs : SignOK c) (v : Vx m) : rr c v = 1 ∨ rr c v = -1 := by
  unfold rr; rcases hs v with e | e <;> rcases eps_sign v.2 with f | f <;> simp [e, f]

lemma sign_cases {t : ℤ} (h : t ≠ 0) : Int.sign t = 1 ∨ Int.sign t = -1 := by
  rcases lt_trichotomy t 0 with h' | h' | h'
  · exact Or.inr (Int.sign_eq_neg_one_of_neg h')
  · exact absurd h' h
  · exact Or.inl (Int.sign_eq_one_of_pos h')

section Basic
variable (hA : PairHyp A L) (ho : IsOrient o)
include hA ho

lemma mat_swap (c : Cfg m) (v w : Vx m) : mat A L o c w v = -mat A L o c v w :=
  omega_swap (P0_skew' hA ho) _ _

variable {V : ℤ} (hB : Big A L V)
include hB

lemma tri {c : Cfg m} (hs : SignOK c) (h1 : I1 c) (q w : Vx m) :
    SL c q w ∨ IsMv A L o c q w ∨ IsSt A L o c q w := by
  by_cases h : SL c q w
  · exact Or.inl h
  · rcases lt_or_gt_of_ne (mat_ne_zero hA ho hB hs h1 h) with h' | h'
    · exact Or.inr (Or.inr ⟨h, h'⟩)
    · exact Or.inr (Or.inl ⟨h, h'⟩)

end Basic

/-! ### The move -/

section Move
variable (hA : PairHyp A L) (ho : IsOrient o) {V : ℤ} (hB : Big A L V)
variable {c : Cfg m} {ap : Vx m} {ρ₀ : ℤ} {q : Vx m} {S : List (Vx m)}
include hA ho hB

/-- `Θ = g_q T_q(1_S) g_q⁻¹`. -/
def Th (c : Cfg m) (q : Vx m) (S : List (Vx m)) : Gam m := c.g q * ofi q.1 (oneS S) * (c.g q)⁻¹

omit hA ho hB in
lemma MoveHyp.hom_S (H : MoveHyp A L o c ap ρ₀ q S) : ∀ a ∈ S, rr c a = rr c q :=
  fun a ha => (H.inv.hom q a H.off (H.res a ha)).symm

omit hA ho hB in
lemma MoveHyp.notin {H : MoveHyp A L o c ap ρ₀ q S} {w : Vx m} (hw : ¬ SL c q w) : w ∉ S :=
  fun h => hw (H.res w h)

lemma MoveHyp.fire (H : MoveHyp A L o c ap ρ₀ q S) :
    (∀ v, (run A L o c S).s v = sgnS S v * c.s v) ∧
    (∀ w, IsMv A L o c q w → (run A L o c S).g w = Th c q S * c.g w) ∧
    (∀ w, ¬ IsMv A L o c q w → (run A L o c S).g w = c.g w) := by
  obtain ⟨h1, h2⟩ := run_fire hA ho H.inv.sgn S H.nd H.res
  refine ⟨h1, fun w hw => ?_, fun w hw => ?_⟩
  · rw [h2, nS_out hA ho hB H.inv.sgn H.inv.i1 H.res H.hom_S hw.1, if_pos hw.2, Th]
  · rw [h2]
    by_cases hq : SL c q w
    · rw [nS_of_SL hA ho H.res hq, ofi_zero]; group
    · rw [nS_out hA ho hB H.inv.sgn H.inv.i1 H.res H.hom_S hq, if_neg (fun h => hw ⟨hq, h⟩), ofi_zero]
      group

open Classical in
/-- The moved group: movers and residents. -/
lemma MoveHyp.rig1 (H : MoveHyp A L o c ap ρ₀ q S) :
    Rigid c (run A L o c S) (fun v => IsMv A L o c q v ∨ SL c q v) (Th c q S)
      (fun v => if SL c q v then -oneS S else 0) (sgnS S) := by
  obtain ⟨hs, hM, hN⟩ := H.fire hA ho hB
  refine ⟨fun v hv => ?_, fun v _ => hs v⟩
  rcases hv with hv | hv
  · rw [hM v hv, if_neg hv.1, ofi_zero, mul_one]
  · have hnm : ¬ IsMv A L o c q v := fun h => h.1 hv
    rw [hN v hnm, if_pos hv]
    obtain ⟨e, d, hd⟩ := hv
    rw [Th, hd, ← e]
    have : ofi q.1 (oneS S) * ofi q.1 d * ofi q.1 (-oneS S) = ofi q.1 d := by
      rw [← ofi_add, ← ofi_add]; congr 1; abel
    calc c.g q * ofi q.1 d = c.g q * (ofi q.1 (oneS S) * ofi q.1 d * ofi q.1 (-oneS S)) := by rw [this]
      _ = _ := by group

/-- The fixed group: stayers and residents. -/
lemma MoveHyp.rig2 (H : MoveHyp A L o c ap ρ₀ q S) :
    Rigid c (run A L o c S) (fun v => IsSt A L o c q v ∨ SL c q v) 1 (fun _ => 0) (sgnS S) := by
  obtain ⟨hs, hM, hN⟩ := H.fire hA ho hB
  refine ⟨fun v hv => ?_, fun v _ => hs v⟩
  have hnm : ¬ IsMv A L o c q v := by
    rcases hv with hv | hv
    · exact fun h => absurd h.2 (not_lt.2 hv.2.le)
    · exact fun h => h.1 hv
  rw [hN v hnm, ofi_zero]; group

lemma MoveHyp.SL_q (H : MoveHyp A L o c ap ρ₀ q S) (v : Vx m) :
    SL (run A L o c S) q v ↔ SL c q v := by
  rcases tri hA ho hB H.inv.sgn H.inv.i1 q v with hv | hv | hv
  · exact (H.rig1 hA ho hB).SL_iff (Or.inr (SL.refl c q)) (Or.inr hv)
  · exact (H.rig1 hA ho hB).SL_iff (Or.inr (SL.refl c q)) (Or.inl hv)
  · exact (H.rig2 hA ho hB).SL_iff (Or.inr (SL.refl c q)) (Or.inl hv)

lemma MoveHyp.vq_M (H : MoveHyp A L o c ap ρ₀ q S) {y : Vx m} (hy : IsMv A L o c q y) {n x h}
    (hv : View c q y n x h) : View (run A L o c S) q y (n + oneS S) x h := by
  have := (H.rig1 hA ho hB).view (Or.inr (SL.refl c q)) (Or.inl hy) hv
  simpa [if_pos (SL.refl c q), if_neg hy.1] using this

lemma MoveHyp.vq_S (H : MoveHyp A L o c ap ρ₀ q S) {z : Vx m} (hz : IsSt A L o c q z) {n x h}
    (hv : View c q z n x h) : View (run A L o c S) q z n x h := by
  have := (H.rig2 hA ho hB).view (Or.inr (SL.refl c q)) (Or.inl hz) hv
  simpa using this

/-- The old letter at `q` between a mover and a stayer. -/
lemma MoveHyp.old_letter (H : MoveHyp A L o c ap ρ₀ q S) {y z : Vx m} (hy : IsMv A L o c q y)
    (hz : IsSt A L o c q z) {ny xy hy' nz xz hz'} (vy : View c q y ny xy hy') (vz : View c q z nz xz hz')
    (gy : GoodL xy) (gz : GoodL xz) : nz - ny = 0 ∨ (Good (nz - ny) ∧ mu (nz - ny) < 0) := by
  by_cases hn : ny = nz
  · left; rw [hn, sub_self]
  right
  have hs := H.inv.sgn
  have vzy := vw_through vz vy (Ne.symm hn)
  have hzy : ¬ SL c z y := View.not_SL vzy
  obtain ⟨n1, x1, h1, v1, g1⟩ := H.inv.i1 z y hzy
  have hx1 := (vw_unique v1 vzy).2.1
  have hgood : Good (ny - nz) := g1 (q.1, ny - nz) (by rw [hx1]; simp)
  have hpos : 0 < mat A L o c z y := H.inv.cond q H.off y z hy.1 hz.1 ⟨_, _, _, _, _, _, vy, vz, hn⟩ hy.2
    (by rw [mat_swap hA ho]; linarith [hz.2])
  have hp := cfg_pair hA ho hB hs vz vy gz gy hgood
  have gq_y : germ A L o c q y = rr c q := by rw [germ, Int.sign_eq_one_of_pos hy.2, one_mul]
  have gq_z : germ A L o c q z = -rr c q := by rw [germ, Int.sign_eq_neg_one_of_neg hz.2]; ring
  rw [Int.sign_eq_one_of_pos hpos, gq_y, gq_z] at hp
  have hr := sq_of_sign (rr_sign hs q)
  have hμ : Int.sign (mu (ny - nz)) = 1 := by linear_combination -hp - Int.sign (mu (ny - nz)) * hr
  refine ⟨by simpa using good_neg hgood, ?_⟩
  rw [mu_sub]; rw [mu_sub] at hμ
  have := Int.sign_pos_iff.1 (by rw [hμ]; norm_num)
  linarith

/-- The new letter at `q` (`N' = n_z − (n_y + 1_S)`) is good with `μ < 0`. -/
lemma MoveHyp.new_letter (H : MoveHyp A L o c ap ρ₀ q S) {y z : Vx m} (hy : IsMv A L o c q y)
    (hz : IsSt A L o c q z) {ny xy hy' nz xz hz'} (vy : View c q y ny xy hy') (vz : View c q z nz xz hz')
    (gy : GoodL xy) (gz : GoodL xz) : Good (nz - (ny + oneS S)) ∧ mu (nz - (ny + oneS S)) < 0 := by
  have := good_sub_oneS H.ne (H.old_letter hA ho hB hy hz vy vz gy gz)
  rwa [sub_sub] at this

/-- Good views from the packet of `q` (old state). -/
lemma MoveHyp.qview (H : MoveHyp A L o c ap ρ₀ q S) {w : Vx m} (hw : ¬ SL c q w) :
    ∃ n x h, View c q w n x h ∧ GoodL x := H.inv.i1 q w hw

/-- Cross chords between a mover and a stayer in the new state. -/
lemma MoveHyp.cross (H : MoveHyp A L o c ap ρ₀ q S) {y z : Vx m} (hy : IsMv A L o c q y)
    (hz : IsSt A L o c q z) :
    (∃ n x h, View (run A L o c S) y z n x h ∧ GoodL x) ∧
    (∃ n x h, View (run A L o c S) z y n x h ∧ GoodL x) := by
  obtain ⟨ny, xy, hy', vy, gy⟩ := H.qview hA ho hB hy.1
  obtain ⟨nz, xz, hz', vz, gz⟩ := H.qview hA ho hB hz.1
  obtain ⟨hg, hμ⟩ := H.new_letter hA ho hB hy hz vy vz gy gz
  have hne : ny + oneS S ≠ nz := fun e => hg.1 (by rw [e, sub_self])
  have vy' := H.vq_M hA ho hB hy vy
  have vz' := H.vq_S hA ho hB hz vz
  refine ⟨⟨_, _, _, vw_through vy' vz' hne, goodL_through gy hg gz⟩,
    ⟨_, _, _, vw_through vz' vy' (Ne.symm hne), goodL_through gz ?_ gy⟩⟩
  have := good_neg hg; rwa [neg_sub] at this

/-- (I1) after the move. -/
lemma MoveHyp.i1' (H : MoveHyp A L o c ap ρ₀ q S) : I1 (run A L o c S) := by
  intro p v hpv
  have R1 := H.rig1 hA ho hB
  have R2 := H.rig2 hA ho hB
  have hs := H.inv.sgn; have h1 := H.inv.i1
  have T := tri hA ho hB hs h1 q
  -- same group: transport
  have g1 : (IsMv A L o c q p ∨ SL c q p) → (IsMv A L o c q v ∨ SL c q v) →
      ∃ n x h, View (run A L o c S) p v n x h ∧ GoodL x := by
    intro hp hv
    obtain ⟨n, x, h, hvw, hg⟩ := h1 p v (fun e => hpv ((R1.SL_iff hp hv).2 e))
    exact ⟨_, _, _, R1.view hp hv hvw, hg⟩
  have g2 : (IsSt A L o c q p ∨ SL c q p) → (IsSt A L o c q v ∨ SL c q v) →
      ∃ n x h, View (run A L o c S) p v n x h ∧ GoodL x := by
    intro hp hv
    obtain ⟨n, x, h, hvw, hg⟩ := h1 p v (fun e => hpv ((R2.SL_iff hp hv).2 e))
    exact ⟨_, _, _, R2.view hp hv hvw, hg⟩
  rcases T p with hp | hp | hp <;> rcases T v with hv | hv | hv
  · exact g1 (Or.inr hp) (Or.inr hv)
  · exact g1 (Or.inr hp) (Or.inl hv)
  · exact g2 (Or.inr hp) (Or.inl hv)
  · exact g1 (Or.inl hp) (Or.inr hv)
  · exact g1 (Or.inl hp) (Or.inl hv)
  · exact (H.cross hA ho hB hp hv).1
  · exact g2 (Or.inl hp) (Or.inr hv)
  · exact (H.cross hA ho hB hv hp).2
  · exact g2 (Or.inl hp) (Or.inl hv)

lemma MoveHyp.sgn' (H : MoveHyp A L o c ap ρ₀ q S) : SignOK (run A L o c S) :=
  (mat_run hA ho S H.inv.sgn).1

/-- Germs at `q` of outsiders are unchanged. -/
lemma MoveHyp.germ_q (H : MoveHyp A L o c ap ρ₀ q S) {y : Vx m} (hy : ¬ SL c q y) :
    germ A L o (run A L o c S) q y = germ A L o c q y := by
  obtain ⟨n, x, h, vy, gy⟩ := H.qview hA ho hB hy
  have hs := H.inv.sgn
  have hs' : (run A L o c S).s y = c.s y := by
    rw [(H.fire hA ho hB).1, sgnS, if_neg (H.notin hy), one_mul]
  rcases tri hA ho hB hs H.inv.i1 q y with h | h | h
  · exact absurd h hy
  · rw [germ_view hA ho hB (H.sgn' hA ho hB) (H.vq_M hA ho hB h vy) gy, germ_view hA ho hB hs vy gy, hs']
  · rw [germ_view hA ho hB (H.sgn' hA ho hB) (H.vq_S hA ho hB h vy) gy, germ_view hA ho hB hs vy gy, hs']

lemma germ_eq_iff {c : Cfg m} (hs : SignOK c) {q y : Vx m} (ρ : ℤ) (hρ : rr c q = ρ) (hρ1 : ρ = 1 ∨ ρ = -1) :
    (germ A L o c q y = ρ ↔ 0 < mat A L o c q y) ∧ (germ A L o c q y = -ρ ↔ mat A L o c q y < 0) := by
  unfold germ; rw [hρ]
  rcases lt_trichotomy (mat A L o c q y) 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h]; rcases hρ1 with e | e <;> subst e <;> simp [h, h.le, not_lt.2 h.le]
  · rw [h]; rcases hρ1 with e | e <;> subst e <;> simp
  · rw [Int.sign_eq_one_of_pos h]; rcases hρ1 with e | e <;> subst e <;> simp [h, not_lt.2 h.le]

/-- New apex condition (I5). -/
lemma MoveHyp.apex' (H : MoveHyp A L o c ap ρ₀ q S) {y z : Vx m} (hy : IsMv A L o c q y)
    (hz : IsSt A L o c q z) : 0 < mat A L o (run A L o c S) z y := by
  obtain ⟨ny, xy, hy', vy, gy⟩ := H.qview hA ho hB hy.1
  obtain ⟨nz, xz, hz', vz, gz⟩ := H.qview hA ho hB hz.1
  obtain ⟨hg, hμ⟩ := H.new_letter hA ho hB hy hz vy vz gy gz
  have hs' := H.sgn' hA ho hB
  have hp := cfg_pair hA ho hB hs' (H.vq_M hA ho hB hy vy) (H.vq_S hA ho hB hz vz) gy gz hg
  rw [H.germ_q hA ho hB hy.1, H.germ_q hA ho hB hz.1, Int.sign_eq_neg_one_of_neg hμ] at hp
  have hr := sq_of_sign (rr_sign H.inv.sgn q)
  have gy' : germ A L o c q y = rr c q := by rw [germ, Int.sign_eq_one_of_pos hy.2, one_mul]
  have gz' : germ A L o c q z = -rr c q := by rw [germ, Int.sign_eq_neg_one_of_neg hz.2]; ring
  rw [gy', gz'] at hp
  have : Int.sign (mat A L o (run A L o c S) y z) = -1 := by linear_combination hp - hr
  rw [mat_swap hA ho]
  have := Int.sign_eq_neg_one_iff_neg.1 this
  linarith

/-- (I2) after the move. -/
lemma MoveHyp.hom' (H : MoveHyp A L o c ap ρ₀ q S) {a a' : Vx m} (ha : ¬ SL (run A L o c S) q a)
    (haa : SL (run A L o c S) a a') : rr (run A L o c S) a = rr (run A L o c S) a' := by
  have hs := H.inv.sgn; have h1 := H.inv.i1
  have hqa : ¬ SL c q a := fun e => ha ((H.SL_q hA ho hB a).2 e)
  have hqa' : ¬ SL c q a' := fun e => ha ((H.SL_q hA ho hB a').2 e |>.trans haa.symm)
  have hr : ∀ v, ¬ SL c q v → rr (run A L o c S) v = rr c v := by
    intro v hv; unfold rr; rw [(H.fire hA ho hB).1, sgnS, if_neg (H.notin hv), one_mul]
  rw [hr a hqa, hr a' hqa']
  -- `a, a'` are in the same group, hence at the same old location with the same sign towards `q`
  have key : SL c a a' ∧ Int.sign (mat A L o c q a) = Int.sign (mat A L o c q a') := by
    rcases tri hA ho hB hs h1 q a with h | h | h <;> rcases tri hA ho hB hs h1 q a' with h' | h' | h'
    all_goals first
      | exact absurd h hqa | exact absurd h' hqa'
      | exact ⟨((H.rig1 hA ho hB).SL_iff (Or.inl h) (Or.inl h')).1 haa,
          by rw [Int.sign_eq_one_of_pos h.2, Int.sign_eq_one_of_pos h'.2]⟩
      | exact ⟨((H.rig2 hA ho hB).SL_iff (Or.inl h) (Or.inl h')).1 haa,
          by rw [Int.sign_eq_neg_one_of_neg h.2, Int.sign_eq_neg_one_of_neg h'.2]⟩
      | exact absurd haa (View.not_SL (H.cross hA ho hB h h').1.choose_spec.choose_spec.choose_spec.1)
      | exact absurd haa (View.not_SL (H.cross hA ho hB h' h).2.choose_spec.choose_spec.choose_spec.1)
  have hp := psl hA ho hB hs h1 key.1 (fun e => hqa e.symm)
  rw [mat_swap hA ho c q a, mat_swap hA ho c q a', Int.sign_neg, Int.sign_neg, key.2] at hp
  have hne : Int.sign (mat A L o c q a') ≠ 0 := by
    rcases sign_cases (mat_ne_zero hA ho hB hs h1 hqa') with e | e <;> rw [e] <;> norm_num
  have : -Int.sign (mat A L o c q a') ≠ 0 := neg_ne_zero.2 hne
  exact mul_left_cancel₀ this hp

/-- Vertices on the far side of `q` (or at `q`) are seen from `a` in one arm. -/
lemma MoveHyp.same_arm (H : MoveHyp A L o c ap ρ₀ q S) {a : Vx m} (ha : ¬ SL c q a) :
    ∃ N, ∀ v, (SL c q v ∨ (IsMv A L o c q a ∧ IsSt A L o c q v) ∨ (IsSt A L o c q a ∧ IsMv A L o c q v)) →
      ∃ x h, View (run A L o c S) a v N x h := by
  obtain ⟨na, xa, ta, va, ga⟩ := H.qview hA ho hB ha
  have hs := H.inv.sgn; have h1 := H.inv.i1
  -- the new view of `a` from `q`
  have hnew : ∃ na', View (run A L o c S) q a na' xa ta ∧
      (∀ v, (IsMv A L o c q a ∧ IsSt A L o c q v) ∨ (IsSt A L o c q a ∧ IsMv A L o c q v) →
        ∃ nv' xv tv, View (run A L o c S) q v nv' xv tv ∧ na' ≠ nv') := by
    rcases tri hA ho hB hs h1 q a with h | h | h
    · exact absurd h ha
    · refine ⟨_, H.vq_M hA ho hB h va, fun v hv => ?_⟩
      rcases hv with ⟨-, hv⟩ | ⟨h', -⟩
      · obtain ⟨nv, xv, tv, vv, gv⟩ := H.qview hA ho hB hv.1
        obtain ⟨hg, -⟩ := H.new_letter hA ho hB h hv va vv ga gv
        exact ⟨_, _, _, H.vq_S hA ho hB hv vv, fun e => hg.1 (by rw [e, sub_self])⟩
      · exact absurd h.2 (not_lt.2 h'.2.le)
    · refine ⟨_, H.vq_S hA ho hB h va, fun v hv => ?_⟩
      rcases hv with ⟨h', -⟩ | ⟨-, hv⟩
      · exact absurd h'.2 (not_lt.2 h.2.le)
      · obtain ⟨nv, xv, tv, vv, gv⟩ := H.qview hA ho hB hv.1
        obtain ⟨hg, -⟩ := H.new_letter hA ho hB hv h vv va gv ga
        exact ⟨_, _, _, H.vq_M hA ho hB hv vv, fun e => hg.1 (by rw [← e, sub_self])⟩
  obtain ⟨na', va', hfar⟩ := hnew
  refine ⟨-ta, fun v hv => ?_⟩
  rcases hv with hv | hv
  · obtain ⟨e, d, hd⟩ := (H.SL_q hA ho hB v).2 hv
    have := vw_back va' d
    rw [← hd] at this
    exact ⟨_, _, by unfold View; rw [← e]; exact this⟩
  · obtain ⟨nv', xv, tv, vv, hne⟩ := hfar v hv
    exact ⟨_, _, vw_through va' vv hne⟩

/-- The old-apex case (A1) in the old state. -/
lemma MoveHyp.a1_old (H : MoveHyp A L o c ap ρ₀ q S) {a y z : Vx m} (haq : ¬ SL c q a) (hapa : SL c ap a)
    (hy : SL c q y ∨ (¬ SL c q y ∧ Int.sign (mat A L o c q y) = Int.sign (mat A L o c q a)))
    (hz : SL c q z ∨ (¬ SL c q z ∧ Int.sign (mat A L o c q z) = Int.sign (mat A L o c q a)))
    (hay : ¬ SL c a y) (haz : ¬ SL c a z) (h1 : 0 < mat A L o c a y) (h2 : 0 < mat A L o c z a) :
    0 < mat A L o c z y := by
  have hs := H.inv.sgn; have hI1 := H.inv.i1
  have hapy : ¬ SL c ap y := fun e => hay (hapa.symm.trans e)
  have hapz : ¬ SL c ap z := fun e => haz (hapa.symm.trans e)
  have gy : germ A L o c ap y = rr c a := by
    rw [germ, psl hA ho hB hs hI1 hapa hapy, Int.sign_eq_one_of_pos h1, one_mul]
  have hz' : mat A L o c a z < 0 := by rw [mat_swap hA ho] at h2; linarith
  have gz : germ A L o c ap z = -rr c a := by
    rw [germ, psl hA ho hB hs hI1 hapa hapz, Int.sign_eq_neg_one_of_neg hz']; ring
  by_cases hra0 : rr c a = ρ₀
  · exact H.inv.apex y z hapy hapz (by rw [gy, hra0]) (by rw [gz, hra0])
  · have hra : rr c a = -ρ₀ := by
      rcases rr_sign hs a with ra | ra <;> rcases H.inv.rho with r0 | r0 <;> simp_all
    obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil S H.ne
    have hqk := H.res k hk
    have hapk : ¬ SL c ap k := fun e => H.off (e.trans hqk.symm)
    have hak : ¬ SL c a k := fun e => hapk (hapa.trans e)
    have hrk := H.hom_S k hk
    have gk : germ A L o c ap k = Int.sign (mat A L o c a k) * rr c a := by
      rw [germ, psl hA ho hB hs hI1 hapa hapk]
    have sres : ∀ w, ¬ SL c q w → Int.sign (mat A L o c k w) = Int.sign (mat A L o c q w) :=
      fun w hw => sign_res hA ho hB hs hI1 hqk hrk hw
    have hka := sres a haq
    rcases sign_cases (mat_ne_zero hA ho hB hs hI1 hak) with sk | sk
    · -- germ of `k` is `−ρ₀`: apex with `z` (germ `ρ₀`)
      have hkz := H.inv.apex z k hapz hapk (by rw [gz, hra]; ring) (by rw [gk, sk, hra, one_mul])
      have hka' : Int.sign (mat A L o c k a) = -1 := by
        rw [mat_swap hA ho, Int.sign_neg, sk]
      rcases hz with hz | ⟨hz1, hz2⟩
      · rw [mat_eq_zero_of_SL hA ho (hqk.symm.trans hz)] at hkz; exact absurd hkz (lt_irrefl 0)
      · have : Int.sign (mat A L o c k z) = -1 := by rw [sres z hz1, hz2, ← hka, hka']
        have := Int.sign_eq_neg_one_iff_neg.1 this; linarith
    · -- germ of `k` is `ρ₀`: apex with `y` (germ `−ρ₀`)
      have hyk := H.inv.apex k y hapk hapy (by rw [gk, sk, hra]; ring) (by rw [gy, hra])
      have hka' : Int.sign (mat A L o c k a) = 1 := by
        rw [mat_swap hA ho, Int.sign_neg, sk]; norm_num
      rcases hy with hy | ⟨hy1, hy2⟩
      · rw [mat_eq_zero_of_SL hA ho (hy.symm.trans hqk)] at hyk; exact absurd hyk (lt_irrefl 0)
      · have : Int.sign (mat A L o c k y) = 1 := by rw [sres y hy1, hy2, ← hka, hka']
        have h3 := Int.sign_eq_one_iff_pos.1 this
        rw [mat_swap hA ho] at hyk; linarith

/-- The cases (A1), (A2) for `y, z` in the group of `a` or at `q`. -/
lemma MoveHyp.a_part (H : MoveHyp A L o c ap ρ₀ q S) {P : Vx m → Prop} {Θ : Gam m} {corr : Vx m → Fin 8 → ℤ}
    (R : Rigid c (run A L o c S) P Θ corr (sgnS S)) {a y z : Vx m}
    (hPdef : ∀ v, P v → SL c q v ∨ (¬ SL c q v ∧ Int.sign (mat A L o c q v) = Int.sign (mat A L o c q a)))
    (hPa : P a) (haq : ¬ SL c q a) (hPy : P y) (hPz : P z)
    (hay : ¬ SL (run A L o c S) a y) (haz : ¬ SL (run A L o c S) a z) (hd : DiffArm (run A L o c S) a y z)
    (h1 : 0 < mat A L o (run A L o c S) a y) (h2 : 0 < mat A L o (run A L o c S) z a) :
    0 < mat A L o (run A L o c S) z y := by
  have hs := H.inv.sgn; have hI1 := H.inv.i1
  have haS : a ∉ S := H.notin haq
  have sg : ∀ v, sgnS S v = if v ∈ S then -1 else 1 := fun v => rfl
  have M := fun {v w} (hv : P v) (hw : P w) => R.hmat hA ho hv hw
  have sameLoc : SL c q y → SL c q z → False := fun hy hz =>
    not_diffArm_of_SL ((R.SL_iff hPy hPz).2 (hy.symm.trans hz)) hd
  by_cases hyS : y ∈ S <;> by_cases hzS : z ∈ S
  · exact (sameLoc (H.res y hyS) (H.res z hzS)).elim
  · -- (A2): `y` fired, `z` in the group of `a`
    rcases hPdef z hPz with hz | ⟨hz1, hz2⟩
    · exact (sameLoc (H.res y hyS) hz).elim
    have e1 := M hPa hPy; have e2 := M hPz hPy
    rw [sg, sg, if_neg haS, if_pos hyS] at e1
    rw [sg, sg, if_neg hzS, if_pos hyS] at e2
    have hqy := H.res y hyS
    have hry := H.hom_S y hyS
    have s1 := sign_res hA ho hB hs hI1 hqy hry hz1
    have s2 := sign_res hA ho hB hs hI1 hqy hry haq
    have hya : 0 < mat A L o c y a := by rw [mat_swap hA ho]; linarith
    have : Int.sign (mat A L o c y z) = 1 := by rw [s1, hz2, ← s2, Int.sign_eq_one_of_pos hya]
    have h3 := Int.sign_eq_one_iff_pos.1 this
    rw [e2, mat_swap hA ho c y z]; linarith
  · -- (A2'): `z` fired, `y` in the group of `a`
    rcases hPdef y hPy with hy | ⟨hy1, hy2⟩
    · exact (sameLoc hy (H.res z hzS)).elim
    have e1 := M hPz hPa; have e2 := M hPz hPy
    rw [sg, sg, if_pos hzS, if_neg haS] at e1
    rw [sg, sg, if_pos hzS, if_neg hyS] at e2
    have hqz := H.res z hzS
    have hrz := H.hom_S z hzS
    have s1 := sign_res hA ho hB hs hI1 hqz hrz hy1
    have s2 := sign_res hA ho hB hs hI1 hqz hrz haq
    have hza : mat A L o c z a < 0 := by linarith
    have : Int.sign (mat A L o c z y) = -1 := by rw [s1, hy2, ← s2, Int.sign_eq_neg_one_of_neg hza]
    have h3 := Int.sign_eq_neg_one_iff_neg.1 this
    rw [e2]; linarith
  · -- (A1): rigid
    have e1 := M hPa hPy; have e2 := M hPz hPa; have e3 := M hPz hPy
    simp only [sg, if_neg haS, if_neg hyS, if_neg hzS, one_mul] at e1 e2 e3
    rw [e1] at h1; rw [e2] at h2; rw [e3]
    have hay' : ¬ SL c a y := fun e => hay ((R.SL_iff hPa hPy).2 e)
    have haz' : ¬ SL c a z := fun e => haz ((R.SL_iff hPa hPz).2 e)
    have hd' : DiffArm c a y z := by
      obtain ⟨n, x, h, n', x', h', vy, vz, hne⟩ := hd
      exact ⟨_, _, _, _, _, _, R.view' hPa hPy vy, R.view' hPa hPz vz, fun e => hne (add_right_cancel e)⟩
    by_cases hap : SL c ap a
    · exact H.a1_old hA ho hB haq hap (hPdef y hPy) (hPdef z hPz) hay' haz' h1 h2
    · exact H.inv.cond a hap y z hay' haz' hd' h1 h2

/-- (I3) after the move. -/
lemma MoveHyp.cond' (H : MoveHyp A L o c ap ρ₀ q S) {a : Vx m} (ha : ¬ SL (run A L o c S) q a) :
    Cond A L o (run A L o c S) a := by
  intro y z hay haz hd h1 h2
  have hs := H.inv.sgn; have hI1 := H.inv.i1
  have haq : ¬ SL c q a := fun e => ha ((H.SL_q hA ho hB a).2 e)
  have T := tri hA ho hB hs hI1 q
  have hsw := mat_swap hA ho (run A L o c S)
  obtain ⟨N, hN⟩ := H.same_arm hA ho hB haq
  have far : ∀ v w, (SL c q v ∨ (IsMv A L o c q a ∧ IsSt A L o c q v) ∨ (IsSt A L o c q a ∧ IsMv A L o c q v)) →
      (SL c q w ∨ (IsMv A L o c q a ∧ IsSt A L o c q w) ∨ (IsSt A L o c q a ∧ IsMv A L o c q w)) →
      ¬ DiffArm (run A L o c S) a v w := by
    intro v w hv hw
    obtain ⟨x, h, vv⟩ := hN v hv
    obtain ⟨x', h', vw⟩ := hN w hw
    exact not_diffArm vv vw
  rcases T a with h0 | haM | haS
  · exact absurd h0 haq
  · have R := H.rig1 hA ho hB
    have hPdef : ∀ v, (IsMv A L o c q v ∨ SL c q v) →
        SL c q v ∨ (¬ SL c q v ∧ Int.sign (mat A L o c q v) = Int.sign (mat A L o c q a)) := by
      rintro v (hv | hv)
      · exact Or.inr ⟨hv.1, by rw [Int.sign_eq_one_of_pos hv.2, Int.sign_eq_one_of_pos haM.2]⟩
      · exact Or.inl hv
    rcases T y with hy | hy | hy <;> rcases T z with hz | hz | hz
    · exact H.a_part hA ho hB R hPdef (Or.inl haM) haq (Or.inr hy) (Or.inr hz) hay haz hd h1 h2
    · exact H.a_part hA ho hB R hPdef (Or.inl haM) haq (Or.inr hy) (Or.inl hz) hay haz hd h1 h2
    · exact absurd hd (far y z (Or.inl hy) (Or.inr (Or.inl ⟨haM, hz⟩)))
    · exact H.a_part hA ho hB R hPdef (Or.inl haM) haq (Or.inl hy) (Or.inr hz) hay haz hd h1 h2
    · exact H.a_part hA ho hB R hPdef (Or.inl haM) haq (Or.inl hy) (Or.inl hz) hay haz hd h1 h2
    · exact H.apex' hA ho hB hy hz
    · exact absurd hd (far y z (Or.inr (Or.inl ⟨haM, hy⟩)) (Or.inl hz))
    · have := H.apex' hA ho hB haM hy; rw [hsw] at this; linarith
    · exact absurd hd (far y z (Or.inr (Or.inl ⟨haM, hy⟩)) (Or.inr (Or.inl ⟨haM, hz⟩)))
  · have R := H.rig2 hA ho hB
    have hPdef : ∀ v, (IsSt A L o c q v ∨ SL c q v) →
        SL c q v ∨ (¬ SL c q v ∧ Int.sign (mat A L o c q v) = Int.sign (mat A L o c q a)) := by
      rintro v (hv | hv)
      · exact Or.inr ⟨hv.1, by rw [Int.sign_eq_neg_one_of_neg hv.2, Int.sign_eq_neg_one_of_neg haS.2]⟩
      · exact Or.inl hv
    rcases T y with hy | hy | hy <;> rcases T z with hz | hz | hz
    · exact H.a_part hA ho hB R hPdef (Or.inl haS) haq (Or.inr hy) (Or.inr hz) hay haz hd h1 h2
    · exact absurd hd (far y z (Or.inl hy) (Or.inr (Or.inr ⟨haS, hz⟩)))
    · exact H.a_part hA ho hB R hPdef (Or.inl haS) haq (Or.inr hy) (Or.inl hz) hay haz hd h1 h2
    · exact absurd hd (far y z (Or.inr (Or.inr ⟨haS, hy⟩)) (Or.inl hz))
    · exact absurd hd (far y z (Or.inr (Or.inr ⟨haS, hy⟩)) (Or.inr (Or.inr ⟨haS, hz⟩)))
    · exact H.apex' hA ho hB hy hz
    · exact H.a_part hA ho hB R hPdef (Or.inl haS) haq (Or.inl hy) (Or.inr hz) hay haz hd h1 h2
    · have := H.apex' hA ho hB hz haS; rw [hsw] at this; linarith
    · exact H.a_part hA ho hB R hPdef (Or.inl haS) haq (Or.inl hy) (Or.inl hz) hay haz hd h1 h2

/-- **Theorem 5.1, inductive step**: a packet move at a non-apex packet preserves the invariant. -/
theorem einv_move (H : MoveHyp A L o c ap ρ₀ q S) : EInv A L o (run A L o c S) q (rr c q) where
  sgn := H.sgn' hA ho hB
  i1 := H.i1' hA ho hB
  hom := fun _ _ ha haa => H.hom' hA ho hB ha haa
  cond := fun _ ha => H.cond' hA ho hB ha
  apex := fun y z hy hz gy gz => by
    have hy' : ¬ SL c q y := fun e => hy ((H.SL_q hA ho hB y).2 e)
    have hz' : ¬ SL c q z := fun e => hz ((H.SL_q hA ho hB z).2 e)
    rw [H.germ_q hA ho hB hy'] at gy
    rw [H.germ_q hA ho hB hz'] at gz
    have G := fun w => germ_eq_iff hA ho hB (y := w) H.inv.sgn (rr c q) rfl (rr_sign H.inv.sgn q)
    exact H.apex' hA ho hB ⟨hy', (G y).1.1 gy⟩ ⟨hz', (G z).2.1 gz⟩
  rho := rr_sign H.inv.sgn q

end Move


end IceComp
