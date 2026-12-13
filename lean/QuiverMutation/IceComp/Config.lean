import QuiverMutation.IceComp.Pair

/-!
# Configurations (`ICEC-PROOF.md` §4 "States")

A configuration assigns to each principal vertex `v` a sign `s_v` and `g_v ∈ Γ`; its vector is
`c_v = s_v · g_v e_v` and it represents the Gram matrix `mat c = (ω(c_v, c_w))`. Mutation at `k`
(`step`): `s_k ↦ −s_k`, and every `w` with `B_kw > 0` gets `g_w ↦ g_k T_k g_k⁻¹ g_w`; then
`mat (step c k) = gmutate k (mat c)` (`mat_step`, by Lemma 1.1). Locations: `SL c v w` (same coset
`g_vH_{t(v)}`); views of `v` from the block node of `p`: `View c p v n x h`. (Z): `mat_eq_zero_of_SL`,
`mat_ne_zero`. Packet sign law `psl`. Pairing in configuration form `cfg_pair`. Firing a set of residents
of one packet: `run_fire`.
-/

namespace IceComp

open Tang Matrix QuiverMutation

variable {m : ℕ}

/-- Principal vertices. -/
abbrev Vx (m : ℕ) := Fin m × Fin 8

/-- A configuration: signs and elements of `Γ`. -/
structure Cfg (m : ℕ) where
  s : Vx m → ℤ
  g : Vx m → Gam m

variable (A : Matrix (Fin m) (Fin m) ℤ) (L : ℤ) (o : Fin m → Fin m → ℤ)

/-- `c_v = s_v · g_v e_v`. -/
def vec (c : Cfg m) (v : Vx m) : Vec m := c.s v • act A L o (c.g v) (Pi.single v 1)

/-- The represented matrix. -/
def mat (c : Cfg m) : Matrix (Vx m) (Vx m) ℤ := gram (P0 A L o) (vec A L o c)

/-- Mutation of a configuration. -/
def step (c : Cfg m) (k : Vx m) : Cfg m where
  s := Function.update c.s k (-c.s k)
  g := fun w => if 0 < mat A L o c k w then c.g k * ofi k.1 (Pi.single k.2 1) * (c.g k)⁻¹ * c.g w else c.g w

/-- Mutation along a word (left to right). -/
def run (c : Cfg m) (ks : List (Vx m)) : Cfg m := ks.foldl (step A L o) c

/-- The initial configuration (`s ≡ 1`, `g ≡ 1`). -/
def c0 : Cfg m := ⟨fun _ => 1, fun _ => 1⟩

/-- Signs are `±1`. -/
def SignOK (c : Cfg m) : Prop := ∀ v, c.s v = 1 ∨ c.s v = -1

/-- `r_v = s_v ε_v`. -/
def rr (c : Cfg m) (v : Vx m) : ℤ := c.s v * eps v.2

/-! ### Linearity of the action -/

variable {A L o}

lemma tv_add (i : Fin m) (n : Fin 8 → ℤ) (y z : Vec m) :
    tv A L o i n (y + z) = tv A L o i n y + tv A L o i n z := by
  funext q
  simp only [tv, Pi.add_apply, ev, omega_add_right]
  split_ifs <;> ring

lemma tv_smul (i : Fin m) (n : Fin 8 → ℤ) (t : ℤ) (z : Vec m) :
    tv A L o i n (t • z) = t • tv A L o i n z := by
  funext q
  simp only [tv, Pi.smul_apply, smul_eq_mul, ev, omega_smul_right]
  split_ifs <;> ring

lemma act_add (g : Gam m) (y z : Vec m) : act A L o g (y + z) = act A L o g y + act A L o g z := by
  induction g using Monoid.CoprodI.induction_on generalizing y z with
  | one => simp [act_one]
  | of i n =>
    have := act_ofi A L o i (Multiplicative.toAdd n)
    simp only [ofi, ofAdd_toAdd] at this
    rw [this, this, this, tv_add]
  | mul g g' hg hg' => rw [act_mul, act_mul, act_mul, hg', hg]

lemma act_smul (g : Gam m) (t : ℤ) (z : Vec m) : act A L o g (t • z) = t • act A L o g z := by
  induction g using Monoid.CoprodI.induction_on generalizing z with
  | one => simp [act_one]
  | of i n =>
    have := act_ofi A L o i (Multiplicative.toAdd n)
    simp only [ofi, ofAdd_toAdd] at this
    rw [this, this, tv_smul]
  | mul g g' hg hg' => rw [act_mul, act_mul, hg', hg]

lemma act_mul_inv_apply (g : Gam m) (z : Vec m) : act A L o g (act A L o g⁻¹ z) = z := by
  rw [← act_mul, mul_inv_cancel, act_one]

lemma sq_of_sign {t : ℤ} (h : t = 1 ∨ t = -1) : t * t = 1 := by rcases h with h | h <;> simp [h]

lemma eps_sign (a : Fin 8) : eps a = 1 ∨ eps a = -1 := by fin_cases a <;> decide

/-- Sign from `0 < e·F·E`. -/
lemma sign_of_pos_mul {e F E : ℤ} (he : e = 1 ∨ e = -1) (h : 0 < e * F * E) :
    Int.sign E = e * Int.sign F := by
  rcases he with he | he <;> subst he
  · rcases lt_trichotomy F 0 with hF | hF | hF
    · have : E < 0 := by nlinarith
      rw [Int.sign_eq_neg_one_of_neg this, Int.sign_eq_neg_one_of_neg hF]; rfl
    · subst hF; simp at h
    · have : 0 < E := by nlinarith
      rw [Int.sign_eq_one_of_pos this, Int.sign_eq_one_of_pos hF]; rfl
  · rcases lt_trichotomy F 0 with hF | hF | hF
    · have : 0 < E := by nlinarith
      rw [Int.sign_eq_one_of_pos this, Int.sign_eq_neg_one_of_neg hF]; rfl
    · subst hF; simp at h
    · have : E < 0 := by nlinarith
      rw [Int.sign_eq_neg_one_of_neg this, Int.sign_eq_one_of_pos hF]; rfl

lemma tv_single_self' (v : Vx m) (h : Fin 8 → ℤ) : tv A L o v.1 h (Pi.single v 1) = Pi.single v 1 :=
  tv_single_self A L o v.1 h v.2

/-! ### The Gram correspondence -/

variable (hA : PairHyp A L) (ho : IsOrient o)
include hA ho

lemma P0_skew' : ∀ a b, P0 A L o b a = -P0 A L o a b := P0_skew hA ho

lemma vec_step {c : Cfg m} (hs : SignOK c) (k : Vx m) :
    vec A L o (step A L o c k) = gramMut (P0 A L o) (vec A L o c) k := by
  funext w
  unfold gramMut
  by_cases hw : w = k
  · subst hw
    have h0 : mat A L o c w w = 0 := omega_self (P0_skew' hA ho) _
    simp [vec, step, h0, neg_smul]
  · rw [if_neg hw]
    have hB : omega (P0 A L o) (vec A L o c k) (vec A L o c w) = mat A L o c k w := rfl
    rw [hB]
    have hsw : (step A L o c k).s w = c.s w := Function.update_of_ne hw _ _
    have hgw : (step A L o c k).g w = if 0 < mat A L o c k w then
        c.g k * ofi k.1 (Pi.single k.2 1) * (c.g k)⁻¹ * c.g w else c.g w := rfl
    rw [vec, hsw, hgw]
    split_ifs with hpos
    · have hp : pos (mat A L o c k w) = mat A L o c k w := max_eq_left hpos.le
      rw [hp]
      set gk := c.g k; set gw := c.g w
      set z := act A L o gk⁻¹ (act A L o gw (Pi.single w 1))
      have hz : act A L o (gk * ofi k.1 (Pi.single k.2 1) * gk⁻¹ * gw) (Pi.single w 1) =
          act A L o gk (tv A L o k.1 (Pi.single k.2 1) z) := by
        simp only [act_mul, act_ofi, z]
      have htv : tv A L o k.1 (Pi.single k.2 1) z = z + ev A L o k.1 z k.2 • Pi.single k 1 := by
        rw [tv_eq_add]; congr 1
        funext q; obtain ⟨q1, q2⟩ := q; obtain ⟨k1, k2⟩ := k
        simp only [onBlock, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Prod.mk.injEq]
        by_cases h1 : q1 = k1 <;> by_cases h2 : q2 = k2 <;> simp [h1, h2]
      set Ω := omega (P0 A L o) (act A L o gk (Pi.single k 1)) (act A L o gw (Pi.single w 1))
      have hmat : mat A L o c k w = c.s k * (c.s w * Ω) := by
        show omega (P0 A L o) (vec A L o c k) (vec A L o c w) = _
        simp only [vec, omega_smul_left, omega_smul_right]; ring
      have h1 := sq_of_sign (hs k); have h2 := sq_of_sign (hs w)
      have hev : ev A L o k.1 z k.2 = c.s k * c.s w * mat A L o c k w := by
        have e1 : ev A L o k.1 z k.2 =
            omega (P0 A L o) (act A L o gk (Pi.single k 1)) (act A L o gk z) := by
          rw [omega_act hA ho]; rfl
        rw [e1, act_mul_inv_apply]
        linear_combination (-(c.s k * c.s w)) * hmat - Ω * h1 - Ω * c.s k * c.s k * h2
      rw [hz, htv, act_add, act_smul, act_mul_inv_apply, hev, smul_add, smul_smul]
      simp only [vec, smul_smul]
      congr 1
      congr 1
      linear_combination (mat A L o c k w * c.s k) * h2
    · have hp : pos (mat A L o c k w) = 0 := max_eq_right (not_lt.1 hpos)
      rw [hp, zero_smul, add_zero]; rfl

lemma signOK_step {c : Cfg m} (hs : SignOK c) (k : Vx m) : SignOK (step A L o c k) := by
  intro v
  by_cases hv : v = k
  · subst hv; simp only [step, Function.update_self]; rcases hs v with h | h <;> simp [h]
  · simp only [step, Function.update_of_ne hv]; exact hs v

theorem mat_step {c : Cfg m} (hs : SignOK c) (k : Vx m) :
    mat A L o (step A L o c k) = gmutate k (mat A L o c) := by
  rw [mat, vec_step hA ho hs, ← gram_gmutate (P0_skew' hA ho)]; rfl

theorem mat_run : ∀ (ks : List (Vx m)) {c : Cfg m}, SignOK c →
    SignOK (run A L o c ks) ∧ mat A L o (run A L o c ks) = gmutateSeq ks (mat A L o c)
  | [], c, hs => ⟨hs, rfl⟩
  | k :: ks, c, hs => by
    have := mat_run ks (signOK_step hA ho hs k)
    refine ⟨this.1, ?_⟩
    show mat A L o (run A L o (step A L o c k) ks) = gmutateSeq ks (gmutate k (mat A L o c))
    rw [this.2, mat_step hA ho hs]

omit hA ho in
lemma signOK_c0 : SignOK (c0 : Cfg m) := fun _ => Or.inl rfl

omit hA ho in
theorem mat_c0 : mat A L o (c0 : Cfg m) = P0 A L o := by
  ext v w
  simp only [mat, gram, vec, c0, one_smul, act_one, omega, single_one_dotProduct, mulVec_single_one]
  rfl

/-! ### Locations and views -/

omit hA ho

/-- Same location: same type and `g_w ∈ g_v H_{t(v)}`. -/
def SL (c : Cfg m) (v w : Vx m) : Prop := v.1 = w.1 ∧ ∃ h, c.g w = c.g v * ofi v.1 h

lemma SL.refl (c : Cfg m) (v : Vx m) : SL c v v := ⟨rfl, 0, by rw [ofi_zero, mul_one]⟩

lemma SL.symm {c : Cfg m} {v w : Vx m} (h : SL c v w) : SL c w v := by
  obtain ⟨e, h, hh⟩ := h
  refine ⟨e.symm, -h, ?_⟩
  rw [hh, ← e, mul_assoc, ← ofi_add, add_neg_cancel, ofi_zero, mul_one]

lemma SL.trans {c : Cfg m} {u v w : Vx m} (h1 : SL c u v) (h2 : SL c v w) : SL c u w := by
  obtain ⟨e1, a, ha⟩ := h1
  obtain ⟨e2, b, hb⟩ := h2
  refine ⟨e1.trans e2, a + b, ?_⟩
  rw [hb, ha, ← e1, mul_assoc, ← ofi_add]

/-- The view of `v` from the block node of `p`. -/
def View (c : Cfg m) (p v : Vx m) (n : Fin 8 → ℤ) (x : List (Syl m)) (h : Fin 8 → ℤ) : Prop :=
  Vw (c.g p) (c.g v) p.1 v.1 n x h

/-- Good chord. -/
def GoodL (x : List (Syl m)) : Prop := ∀ s ∈ x, Good s.2

/-- (I1): every chord between occupied locations is good. -/
def I1 (c : Cfg m) : Prop := ∀ p v, ¬ SL c p v → ∃ n x h, View c p v n x h ∧ GoodL x

lemma View.not_SL {c : Cfg m} {p v : Vx m} {n x h} (hv : View c p v n x h) : ¬ SL c p v := by
  rintro ⟨e, a, ha⟩
  obtain ⟨hr, hf, hl, hn, he⟩ := hv
  have : ofi p.1 n * lp x * ofi v.1 h = lp [] * ofi v.1 (-a) * (ofi v.1 (-a))⁻¹ * ofi p.1 a := by
    rw [← he, ha]; simp [mul_assoc]
  -- `lp x = T_i(a - n - h)` forces `x = []`
  have h2 : ofi p.1 n * (lp x * ofi v.1 h) = ofi p.1 a := by
    rw [← mul_assoc, ← he, ha, inv_mul_cancel_left]
  have h3 : lp x * ofi p.1 (h - (a - n)) = lp [] := by
    rw [← e] at h2
    rw [lp_nil, sub_eq_add_neg, ofi_add, ← ofi_inv]
    have : lp x * ofi p.1 h = (ofi p.1 n)⁻¹ * ofi p.1 a := by rw [← h2]; group
    rw [← mul_assoc, this, ofi_inv, ofi_inv, ← ofi_add, ← ofi_add, ← ofi_zero p.1]
    congr 1; ring
  have := tail_unique hr red_nil (e ▸ hl) (by simp) h3
  exact hn this.2 e.symm

lemma View.transport {c c' : Cfg m} {p v : Vx m} {n x h} (hv : View c p v n x h) (Θ : Gam m)
    (a b : Fin 8 → ℤ) (hp : c'.g p = Θ * c.g p * ofi p.1 a) (hvv : c'.g v = Θ * c.g v * ofi v.1 b) :
    View c' p v (n - a) x (h + b) := by
  obtain ⟨hr, hf, hl, hn, he⟩ := hv
  refine ⟨hr, hf, hl, hn, ?_⟩
  rw [hp, hvv]
  have e : (Θ * c.g p * ofi p.1 a)⁻¹ * (Θ * c.g v * ofi v.1 b) =
      (ofi p.1 a)⁻¹ * ((c.g p)⁻¹ * c.g v) * ofi v.1 b := by group
  rw [e, he, ofi_inv, sub_eq_add_neg, ofi_add, ofi_add, ofi_comm p.1 n (-a)]; group

lemma View.shift {c : Cfg m} {p p' v : Vx m} {n x h} (hv : View c p v n x h) (hpp : SL c p p') :
    ∃ a, View c p' v (n - a) x h := by
  obtain ⟨e, a, ha⟩ := hpp
  refine ⟨a, ?_⟩
  obtain ⟨hr, hf, hl, hn, he⟩ := hv
  refine ⟨hr, e ▸ hf, hl, e ▸ hn, ?_⟩
  rw [ha, ← e]
  have : (c.g p * ofi p.1 a)⁻¹ * c.g v = (ofi p.1 a)⁻¹ * ((c.g p)⁻¹ * c.g v) := by group
  rw [this, he, ofi_inv, sub_eq_add_neg, ofi_add, ofi_comm p.1 n (-a)]; group

variable (A L o)

/-- The vector of a viewed vertex. -/
lemma vec_of_view {c : Cfg m} {p v : Vx m} {n x h} (hv : View c p v n x h) :
    vec A L o c v = c.s v • act A L o (c.g p) (tv A L o p.1 n (act A L o (lp x) (Pi.single v 1))) := by
  obtain ⟨-, -, -, -, he⟩ := hv
  have : c.g v = c.g p * (ofi p.1 n * lp x * ofi v.1 h) := by rw [← he, mul_inv_cancel_left]
  rw [vec, this]
  simp only [act_mul, act_ofi, tv_single_self']

variable {A L o}
include hA ho

/-- Evaluation of a viewed vertex at the viewing block. -/
lemma omega_view {c : Cfg m} {p v : Vx m} {n x h} (hv : View c p v n x h) (a : Fin 8) :
    omega (P0 A L o) (act A L o (c.g p) (Pi.single (p.1, a) 1)) (vec A L o c v) =
      c.s v * ev A L o p.1 (act A L o (lp x) (Pi.single v 1)) a := by
  rw [vec_of_view A L o hv, omega_smul_right, omega_act hA ho, tv_eq_add, omega_add_right]
  have : omega (P0 A L o) (Pi.single (p.1, a) 1)
      (onBlock p.1 fun b => n b * ev A L o p.1 (act A L o (lp x) (Pi.single v 1)) b) = 0 :=
    ev_onBlock_self A L o p.1 _ a
  rw [this, add_zero]; rfl

lemma mat_view {c : Cfg m} {p v : Vx m} {n x h} (hv : View c p v n x h) :
    mat A L o c p v = c.s p * c.s v * ev A L o p.1 (act A L o (lp x) (Pi.single v 1)) p.2 := by
  have := omega_view hA ho hv p.2
  show omega (P0 A L o) (vec A L o c p) (vec A L o c v) = _
  rw [vec, omega_smul_left, this]; ring

/-- (Z), first half. -/
lemma mat_eq_zero_of_SL {c : Cfg m} {v w : Vx m} (h : SL c v w) : mat A L o c v w = 0 := by
  obtain ⟨e, a, ha⟩ := h
  show omega (P0 A L o) (vec A L o c v) (vec A L o c w) = 0
  simp only [vec, omega_smul_left, omega_smul_right, ha, act_mul]
  rw [e, act_ofi_single, omega_act hA ho]
  obtain ⟨i, b⟩ := v; obtain ⟨j, b'⟩ := w
  simp only at e; subst e
  simp [omega, single_one_dotProduct, mulVec_single_one, P0_apply]

variable {V : ℤ} (hB : Big A L V)
include hB

/-- Sign of an entry through a good view. -/
lemma sign_mat_view {c : Cfg m} (hs : SignOK c) {p v : Vx m} {n x h} (hv : View c p v n x h)
    (hg : GoodL x) :
    Int.sign (mat A L o c p v) =
      c.s p * c.s v * eps p.2 * Int.sign (Phi o p.1 (act A L o (lp x) (Pi.single v 1))) := by
  obtain ⟨hne, κ, hI⟩ := inv_of_vw hA ho hB hv hg v.2
  have h1 := ev_sign hA hB hI hne p.2
  have h2 := sign_of_pos_mul (eps_sign p.2) h1
  rw [mat_view hA ho hv, Int.sign_mul, Int.sign_mul, h2]
  rcases hs p with e1 | e1 <;> rcases hs v with e2 | e2 <;> simp [e1, e2] <;> ring

/-- (Z), second half. -/
lemma mat_ne_zero {c : Cfg m} (hs : SignOK c) (h1 : I1 c) {p v : Vx m} (h : ¬ SL c p v) :
    mat A L o c p v ≠ 0 := by
  obtain ⟨n, x, hh, hv, hg⟩ := h1 p v h
  obtain ⟨hne, κ, hI⟩ := inv_of_vw hA ho hB hv hg v.2
  have h2 := ev_sign hA hB hI hne p.2
  rw [mat_view hA ho hv]
  have hev : ev A L o p.1 (act A L o (lp x) (Pi.single v 1)) p.2 ≠ 0 := by
    intro e; rw [e, mul_zero] at h2; exact lt_irrefl _ h2
  have hsp : c.s p ≠ 0 := by rcases hs p with e | e <;> simp [e]
  have hsv : c.s v ≠ 0 := by rcases hs v with e | e <;> simp [e]
  exact mul_ne_zero (mul_ne_zero hsp hsv) hev

/-- **Packet sign law**: within a packet, `sign B_{v·}` on outsiders is `r_v` times a common germ. -/
theorem psl {c : Cfg m} (hs : SignOK c) (h1 : I1 c) {v v' k : Vx m} (hvv : SL c v v') (hk : ¬ SL c v k) :
    Int.sign (mat A L o c v k) * rr c v = Int.sign (mat A L o c v' k) * rr c v' := by
  obtain ⟨n, x, hh, hv, hg⟩ := h1 v k hk
  obtain ⟨a, hv'⟩ := hv.shift hvv
  rw [sign_mat_view hA ho hB hs hv hg, sign_mat_view hA ho hB hs hv' hg, hvv.1]
  unfold rr
  have h1 := sq_of_sign (hs v); have h2 := sq_of_sign (hs v')
  have h3 := sq_of_sign (eps_sign v.2); have h4 := sq_of_sign (eps_sign v'.2)
  set F := Int.sign (Phi o v'.1 (act A L o (lp x) (Pi.single k 1)))
  linear_combination (c.s k * F) * (eps v.2 * eps v.2 * h1 + h3 - eps v'.2 * eps v'.2 * h2 - h4)

/-- The germ of `y` at the packet of `p`. -/
def germ (A : Matrix (Fin m) (Fin m) ℤ) (L : ℤ) (o : Fin m → Fin m → ℤ) (c : Cfg m) (p y : Vx m) : ℤ :=
  Int.sign (mat A L o c p y) * rr c p

/-- The germ through a good view. -/
lemma germ_view {c : Cfg m} (hs : SignOK c) {p v : Vx m} {n x h} (hv : View c p v n x h) (hg : GoodL x) :
    germ A L o c p v = c.s v * Int.sign (Phi o p.1 (act A L o (lp x) (Pi.single v 1))) := by
  rw [germ, sign_mat_view hA ho hB hs hv hg, rr]
  have h1 := sq_of_sign (hs p); have h3 := sq_of_sign (eps_sign p.2)
  linear_combination (c.s v * Int.sign (Phi o p.1 (act A L o (lp x) (Pi.single v 1)))) *
    (eps p.2 * eps p.2 * h1 + h3)

/-- **Lemma 4.2 in configuration form**: `y, z` in arms `n ≠ n'` at the packet of `p`. -/
theorem cfg_pair {c : Cfg m} (hs : SignOK c) {p y z : Vx m} {n x h n' x' h'}
    (hy : View c p y n x h) (hz : View c p z n' x' h') (gx : GoodL x) (gx' : GoodL x')
    (hN : Good (n' - n)) :
    Int.sign (mat A L o c y z) = -(germ A L o c p y * germ A L o c p z * Int.sign (mu (n' - n))) := by
  obtain ⟨hne, κ, hI⟩ := inv_of_vw hA ho hB hy gx y.2
  obtain ⟨hne', κ', hI'⟩ := inv_of_vw hA ho hB hz gx' z.2
  have hp := pair_sign hA ho hB hI hI' hne hne' hN
  rw [germ_view hA ho hB hs hy gx, germ_view hA ho hB hs hz gx']
  show Int.sign (omega (P0 A L o) (vec A L o c y) (vec A L o c z)) = _
  rw [vec_of_view A L o hy, vec_of_view A L o hz, omega_smul_left, omega_smul_right, omega_act hA ho]
  set ζ := act A L o (lp x) (Pi.single y 1)
  set ζ' := act A L o (lp x') (Pi.single z 1)
  have e1 : omega (P0 A L o) (tv A L o p.1 n ζ) (tv A L o p.1 n' ζ') =
      omega (P0 A L o) ζ (tv A L o p.1 (n' - n) ζ') := by
    rw [← omega_tv hA ho p.1 (-n), tv_tv, tv_tv, neg_add_cancel, tv_zero, neg_add_eq_sub]
  rw [e1, Int.sign_mul, Int.sign_mul, hp]
  rcases hs y with e1 | e1 <;> rcases hs z with e2 | e2 <;> simp [e1, e2] <;> ring

end IceComp
