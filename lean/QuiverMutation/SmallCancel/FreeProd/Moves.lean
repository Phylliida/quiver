import QuiverMutation.SmallCancel.FreeProd.Corners
import QuiverMutation.SmallCancel.FreeProd.Replace
import QuiverMutation.SmallCancel.Diagram.Remove

/-!
# The reductions of a diagram over `C₂ * C₂ * C₂ * K` (free products, part 5)

`docs/small-cancellation/DESIGN-DIAGRAMS.md`, §8. `Valid D`: the invariant with `Good'` faces, and the outer face
read from `D.o` has value `ofK k` with `k ≠ 1`. Each reduction produces a valid diagram with fewer live darts.

* `outer_fold`: fold two consecutive darts `x, x⁻¹` of the outer face;
* `move_outer_t`: the outer face contains a letter `t` (pinch + fold).
-/

namespace SmallCancel.FP

open SmallCancel SmallCancel.Diagram Monoid Equiv

set_option linter.unusedSectionVars false

variable {K : Type} [Group K] {E : Type*} [Fintype E] [DecidableEq E]
variable {W : ℕ} {h : Fin W → List (Fin 3)} {g : Fin W → K}

open Classical in
theorem live_le_of_ghost {φ φ' : Perm (E × Bool)} (h : ∀ w, ghost φ w → ghost φ' w) : live φ' ≤ live φ := by
  unfold live
  exact Finset.card_le_card fun w hw => by simp at hw ⊢; exact fun hg => hw (h w hg)

/-- Splitting an exempt face (containing `D.o` or `m`) into a good face `x :: X` and the rest. -/
theorem split_face {A : Type*} {inv : A → A} {Good : List A → Prop}
    (hGood : ∀ l l', l.IsRotated l' → Good l → Good l') {D : Diag E A} {m : E × Bool}
    (hI : Inv inv Good D m) {x y : E × Bool} {X Y : List (E × Bool)} (hc : Cyc D.φ x (X ++ y :: Y))
    (hex : D.o ∈ y :: Y ∨ m ∈ y :: Y) (hoX : D.o ∉ x :: X) (hmX : m ∉ x :: X)
    (hg : Good ((x :: X).map D.lab)) (hxg : ¬ ghost D.φ x) :
    Inv inv Good ⟨swap x y * D.φ, D.lab, D.o⟩ m ∧ Cyc (swap x y * D.φ) y Y ∧
      Cyc (swap x y * D.φ) x X ∧ (∀ w, ghost D.φ w → ghost (swap x y * D.φ) w) ∧
      (∀ z C, Cyc D.φ z C → x ∉ z :: C → Cyc (swap x y * D.φ) z C) := by
  have hsp := hc.split
  have hnd := hc.nodup
  have hxy : x ≠ y := by
    intro h; rw [← List.cons_append, List.nodup_append] at hnd
    exact hnd.2.2 _ List.mem_cons_self _ List.mem_cons_self h
  set φ' := swap x y * D.φ
  have he' := euler_swap_split hxy ((hc.sameCycle_iff).2 (by simp)) hI.1
  have hxF : ∀ w, D.φ.SameCycle x w ↔ w ∈ x :: (X ++ y :: Y) := fun w => hc.sameCycle_iff
  -- faces avoiding the split face are unchanged
  have hkeep : ∀ z C, Cyc D.φ z C → x ∉ z :: C → Cyc φ' z C := by
    intro z C hz hxz
    refine hz.of_not_mem hxz (fun h => hxz ?_)
    have h1 : D.φ.SameCycle z y := (hz.sameCycle_iff).2 h
    have h2 : D.φ.SameCycle x y := (hxF y).2 (by simp)
    exact (hz.sameCycle_iff).1 (h1.trans h2.symm)
  have hnotF : ∀ z C, Cyc D.φ z C → x ∉ z :: C → ∀ w ∈ z :: C, w ∉ x :: (X ++ y :: Y) := by
    intro z C hz hxz w hw hwF
    exact hxz ((hz.sameCycle_iff).1 (((hz.sameCycle_iff).2 hw).trans ((hxF w).2 hwF).symm))
  refine ⟨⟨he', hI.2.1, ?_⟩, hsp.2, hsp.1, fun w hw => ?_, hkeep⟩
  · intro z C hz hzg hzo hzm
    simp only at hz hzg hzo ⊢
    by_cases hzx : z ∈ x :: X
    · exact hGood _ _ ((hsp.1.isRotated_of_mem hzx hz).map D.lab).symm hg
    · have hzy : z ∉ y :: Y := by
        intro h
        have hyz : φ'.SameCycle y z := (hsp.2.sameCycle_iff).2 h
        rcases hex with he | he
        · exact hzo (((hsp.2.sameCycle_iff).2 he).symm.trans hyz)
        · exact hzm (((hsp.2.sameCycle_iff).2 he).symm.trans hyz)
      obtain ⟨C₀, h0⟩ := exists_cyc D.φ z
      have hzF : z ∉ x :: (X ++ y :: Y) := by
        simp only [List.mem_cons, List.mem_append] at hzx hzy ⊢; tauto
      have hxz : x ∉ z :: C₀ := fun h => hzF ((hxF z).1 (((h0.sameCycle_iff).2 h).symm))
      have hC : C = C₀ := hz.unique (hkeep z C₀ h0 hxz)
      rw [hC]
      have hold : ∀ e, ¬ φ'.SameCycle e z → ¬ D.φ.SameCycle e z := by
        intro e he hez
        obtain ⟨Ce, hce⟩ := exists_cyc D.φ e
        have hee : x ∉ e :: Ce := by
          intro hx
          have h1 : D.φ.SameCycle e x := (hce.sameCycle_iff).2 hx
          exact hzF ((hxF z).1 (h1.symm.trans hez))
        exact he (((hkeep e Ce hce hee).sameCycle_iff).2 ((hce.sameCycle_iff).1 hez))
      refine hI.2.2 z C₀ h0 (fun hgz => hzg ?_) (hold _ hzo) (hold _ hzm)
      exact (hkeep z [rev z] hgz.cyc (by rwa [h0.unique hgz.cyc] at hxz)).ghost
  · have hxw : x ∉ w :: [rev w] := by
      intro h
      have h1 : D.φ.SameCycle w x := (hw.cyc.sameCycle_iff).2 h
      exact hxg ((ghost_comp (compSetoid_of_sameCycle h1)).1 hw)
    exact (hkeep w [rev w] hw.cyc hxw).ghost

/-- The outer face read from `D.o` has value `ofK k` with `k ≠ 1`. -/
def OuterVal (D : Diag E (Lbl K)) : Prop :=
  ∃ Ω, Cyc D.φ D.o Ω ∧ ∃ k : K, k ≠ 1 ∧ val ((D.o :: Ω).map D.lab) = ofK k

/-- Valid diagrams. -/
def Valid (h : Fin W → List (Fin 3)) (g : Fin W → K) (D : Diag E (Lbl K)) : Prop :=
  Inv Lbl.inv (Good' h g) D D.o ∧ OuterVal D

theorem good'_rot : ∀ l l' : List (Lbl K), l.IsRotated l' → Good' h g l → Good' h g l' :=
  fun _ _ hl hg => hg.rotated hl

/-- Folding two consecutive darts of the outer face with inverse labels. -/
theorem outer_fold {D : Diag E (Lbl K)} (hI : Inv Lbl.inv (Good' h g) D D.o)
    {DP DS : List (E × Bool)} {d₁ d₂ : E × Bool} {Ω : List (E × Bool)} (hΩ : Cyc D.φ D.o Ω)
    (hsplit : D.o :: Ω = DP ++ d₁ :: d₂ :: DS) (hlab : D.lab d₂ = Lbl.inv (D.lab d₁))
    (hne : DS ++ DP ≠ []) :
    ∃ D' : Diag E (Lbl K), D'.lab = D.lab ∧ Inv Lbl.inv (Good' h g) D' D'.o ∧
      live D'.φ + 2 ≤ live D.φ ∧ ∃ Ω', Cyc D'.φ D'.o Ω' ∧
        (D'.o :: Ω').map D.lab = (DP ++ DS).map D.lab := by
  have hM : Cyc D.φ d₁ (d₂ :: (DS ++ DP)) := by
    have := hΩ.of_append' hsplit; simpa using this
  have ho : D.φ.SameCycle D.o d₁ := (hΩ.sameCycle_iff).2 (by rw [hsplit]; simp)
  have hl : ¬ ghost D.φ d₁ := by
    intro hg
    have := hM.unique hg.cyc
    simp only [List.cons.injEq] at this
    exact hne this.2
  obtain ⟨φ', hlive, hrest, hinv'⟩ := fold_outer Lbl.inv_inv hI hM ho hl hlab
  obtain ⟨q, Q', hq⟩ : ∃ q Q', DS ++ DP = q :: Q' := by
    cases hh : DS ++ DP with
    | nil => exact absurd hh hne
    | cons q Q' => exact ⟨q, Q', rfl⟩
  have hR := hrest q Q' hq
  have hls : ∀ w, D.lab (sub d₂ d₁ w) = D.lab w := lab_sub Lbl.inv_inv hI hlab
  -- the new outer dart: the image of the first dart of `DP ++ DS`
  obtain ⟨o', Ω', ho', hΩ'⟩ : ∃ o' Ω', o' :: Ω' = (DP ++ DS).map (sub d₂ d₁) ∧ Cyc φ' o' Ω' := by
    cases DP with
    | nil =>
      simp only [List.append_nil] at hq
      exact ⟨_, _, by simp [hq], hR⟩
    | cons p DP' =>
      refine ⟨sub d₂ d₁ p, DP'.map (sub d₂ d₁) ++ DS.map (sub d₂ d₁), by simp, ?_⟩
      exact hR.of_append' (U := DS.map (sub d₂ d₁)) (W := DP'.map (sub d₂ d₁))
        (by rw [← List.map_cons, ← hq]; simp)
  have hso : φ'.SameCycle (sub d₂ d₁ q) o' := by
    apply (hR.sameCycle_iff).2
    rw [← List.map_cons, ← hq]
    have : o' ∈ (DP ++ DS).map (sub d₂ d₁) := by rw [← ho']; exact List.mem_cons_self
    simp only [List.mem_map, List.mem_append] at this ⊢
    obtain ⟨w, hw, hw'⟩ := this
    exact ⟨w, by tauto, hw'⟩
  refine ⟨⟨φ', D.lab, o'⟩, rfl, hinv' o' ⟨q, Q', hq, hso⟩, hlive, Ω', hΩ', ?_⟩
  show (o' :: Ω').map D.lab = _
  rw [ho', List.map_map]
  exact List.map_congr_left fun w _ => hls w

theorem lev_tt (i : Fin 3) : lev (Lbl.t i : Lbl K) * lev (Lbl.t i) = 1 := by
  simp only [lev, ← map_mul]
  have h2 : (c2 * c2 : Multiplicative (ZMod 2)) = 1 := by decide
  erw [h2, map_one]

/-- **The outer face contains a letter `t`**: pinch off the innermost `K`-run and fold. -/
theorem move_outer_t (hg1 : ∀ j, g j ≠ 1) {D : Diag E (Lbl K)} (hV : Valid h g D)
    {Ω : List (E × Bool)} (hΩ : Cyc D.φ D.o Ω) {k : K} (hk : k ≠ 1)
    (hval : val ((D.o :: Ω).map D.lab) = ofK k) (ht : ∃ i, Lbl.t i ∈ (D.o :: Ω).map D.lab) :
    ∃ D' : Diag E (Lbl K), Valid h g D' ∧ live D'.φ < live D.φ := by
  obtain ⟨hI, -⟩ := hV
  obtain ⟨P, Y, S, i, hω, hY, hY1⟩ := pattern_of_mem_K hval ht
  obtain ⟨DP, DR, hD1, hDP, hDR⟩ := List.map_eq_append_iff.1 hω
  obtain ⟨d₁, DR', rfl, hd₁, hDR'⟩ := List.map_eq_cons_iff.1 hDR
  obtain ⟨DY, DR'', rfl, hDY, hDR''⟩ := List.map_eq_append_iff.1 hDR'
  obtain ⟨d₂, DS, rfl, hd₂, hDS⟩ := List.map_eq_cons_iff.1 hDR''
  have hvP : val (P ++ S) = ofK k := by
    rw [← hval, hω, val_append, val_append, val_cons, val_append, val_cons, hY1, one_mul,
      ← mul_assoc (lev (Lbl.t i)) (lev (Lbl.t i)), lev_tt, one_mul]
  have hne : DS ++ DP ≠ [] := by
    intro h0
    rw [List.append_eq_nil_iff] at h0
    obtain ⟨rfl, rfl⟩ := h0
    simp at hDP hDS
    subst hDP; subst hDS
    simp at hvP
    exact hk (ofK_injective (by rw [← hvP, map_one]))
  have hlab : D.lab d₂ = Lbl.inv (D.lab d₁) := by rw [hd₁, hd₂]; rfl
  -- pinch off `DY` (if nonempty), obtaining a diagram whose outer face is `DP ++ d₁ :: d₂ :: DS`
  obtain ⟨D₁, hlab₁, hI₁, hlive₁, Ω₁, hΩ₁, hsplit₁⟩ : ∃ D₁ : Diag E (Lbl K), D₁.lab = D.lab ∧
      Inv Lbl.inv (Good' h g) D₁ D₁.o ∧ live D₁.φ ≤ live D.φ ∧ ∃ Ω₁, Cyc D₁.φ D₁.o Ω₁ ∧
        D₁.o :: Ω₁ = DP ++ d₁ :: d₂ :: DS := by
    cases DY with
    | nil => exact ⟨D, rfl, hI, le_rfl, Ω, hΩ, by simpa using hD1⟩
    | cons x X =>
      have hoDP : D.o ∈ DP ++ [d₁] := by
        cases DP with
        | nil => simp only [List.nil_append, List.cons_append, List.cons.injEq] at hD1; simp [hD1.1]
        | cons p DP' => simp only [List.cons_append, List.cons.injEq] at hD1; simp [hD1.1]
      have hD1' : D.o :: Ω = (DP ++ [d₁]) ++ x :: (X ++ d₂ :: DS) := by rw [hD1]; simp
      have hc : Cyc D.φ x (X ++ d₂ :: (DS ++ DP ++ [d₁])) := by
        have := hΩ.of_append' (y := x) (U := DP ++ [d₁]) (W := X ++ d₂ :: DS) hD1'
        simpa using this
      have hnd := hΩ.nodup
      rw [hD1'] at hnd
      have hoX : D.o ∉ x :: X := by
        intro h
        rw [List.nodup_append] at hnd
        exact hnd.2.2 _ hoDP _ (by simp only [List.mem_cons, List.mem_append] at h ⊢; tauto) rfl
      have hoy : D.o ∈ d₂ :: (DS ++ DP ++ [d₁]) := by
        simp only [List.mem_cons, List.mem_append] at hoDP ⊢; tauto
      have hgood : Good' h g ((x :: X).map D.lab) := by
        right
        refine ⟨by simp, ?_⟩
        rw [hDY]; exact hY1
      have hxg : ¬ ghost D.φ x := by
        intro hg
        have := hc.unique hg.cyc
        have hl := congrArg List.length this
        simp at hl
        omega
      obtain ⟨hI₁, hc₁, -, hgh₁, -⟩ := split_face good'_rot hI hc (Or.inl hoy) hoX hoX hgood hxg
      refine ⟨⟨swap x d₂ * D.φ, D.lab, D.o⟩, rfl, hI₁, live_le_of_ghost hgh₁, ?_⟩
      obtain ⟨o, W', hoW⟩ : ∃ o W', DP ++ [d₁] = o :: W' := by
        cases DP with
        | nil => exact ⟨d₁, [], rfl⟩
        | cons p DP' => exact ⟨p, DP' ++ [d₁], rfl⟩
      have ho : D.o = o := by
        have := congrArg List.head? hD1'
        rw [hoW] at this; simpa using this
      refine ⟨W' ++ d₂ :: DS, ?_, ?_⟩
      · show Cyc (swap x d₂ * D.φ) D.o _
        rw [ho]
        exact hc₁.of_append' (U := d₂ :: DS) (W := W') (by simp [← hoW])
      · show D.o :: _ = _
        rw [ho, show o :: (W' ++ d₂ :: DS) = (o :: W') ++ d₂ :: DS by simp, ← hoW]; simp
  obtain ⟨D', hlab', hI', hlive', Ω', hΩ', hmap⟩ := outer_fold hI₁ hΩ₁ hsplit₁ (by rw [hlab₁]; exact hlab) hne
  refine ⟨D', ⟨hI', Ω', hΩ', k, hk, ?_⟩, by omega⟩
  rw [hlab', hmap, hlab₁, List.map_append, hDP, hDS]
  exact hvP

/-! ### Leaves -/

/-- An all-`K` outer face can be read from any of its darts. -/
theorem rebase {D : Diag E (Lbl K)} {Ω : List (E × Bool)} (hΩ : Cyc D.φ D.o Ω) {k : K}
    (hval : val ((D.o :: Ω).map D.lab) = ofK k) (hk : k ≠ 1)
    (hK : ∀ a ∈ (D.o :: Ω).map D.lab, a.sym = none) {b : E × Bool} (hb : b ∈ D.o :: Ω) :
    ∃ Ωb, Cyc D.φ b Ωb ∧ ∃ k' : K, k' ≠ 1 ∧ val ((b :: Ωb).map D.lab) = ofK k' := by
  obtain ⟨Ωb, hΩb⟩ := exists_cyc D.φ b
  refine ⟨Ωb, hΩb, ?_⟩
  obtain ⟨n, hn⟩ := (hΩ.isRotated_of_mem hb hΩb).symm
  have hrot : ((D.o :: Ω).map D.lab).rotate n = (b :: Ωb).map D.lab := by rw [← List.map_rotate, hn]
  set pre := ((D.o :: Ω).map D.lab).take (n % ((D.o :: Ω).map D.lab).length)
  have hpre : ∀ a ∈ pre, a.sym = none := fun a ha => hK a (List.mem_of_mem_take ha)
  obtain ⟨c, hc⟩ := val_rotate ((D.o :: Ω).map D.lab) n
  refine ⟨(kval pre)⁻¹ * k * kval pre, ?_, ?_⟩
  · intro h1; apply hk
    calc k = kval pre * ((kval pre)⁻¹ * k * kval pre) * (kval pre)⁻¹ := by group
      _ = 1 := by rw [h1]; group
  · rw [← hrot]
    have hrot' := List.rotate_eq_drop_append_take_mod (l := (D.o :: Ω).map D.lab) (n := n)
    rw [hrot', val_append]
    have hsplit : val ((D.o :: Ω).map D.lab) = val pre * val (((D.o :: Ω).map D.lab).drop
        (n % ((D.o :: Ω).map D.lab).length)) := by rw [← val_append, List.take_append_drop]
    have hd : val (((D.o :: Ω).map D.lab).drop (n % ((D.o :: Ω).map D.lab).length)) =
        (val pre)⁻¹ * ofK k := by rw [← hval, hsplit]; group
    rw [hd, val_of_K hpre]
    simp [map_mul, map_inv, mul_assoc]

/-- A relator reading never contains `t i t i`. -/
theorem relGood_no_tt (hred : ∀ j, (h j).IsChain (· ≠ ·)) (hg1 : ∀ j, g j ≠ 1) {i : Fin 3}
    {S : List (Lbl K)} (hg : RelGood h g (Lbl.t i :: Lbl.t i :: S)) : False := by
  obtain ⟨j, ε, κ, hκ, hr⟩ := hg
  obtain ⟨r, hr'⟩ := (hr.trans (word_rot_cw (h j) ε κ)).symm
  obtain ⟨T, hT⟩ : ∃ T : List (Fin 3), T = (if ε then h j else (h j).reverse) := ⟨_, rfl⟩
  have hTred : T.IsChain (· ≠ ·) := by
    rw [hT]; split_ifs
    · exact hred j
    · exact List.isChain_reverse.2 (by simpa [ne_comm] using hred j)
  have hcw : cw (h j) ε κ = κ.map Lbl.k ++ T.map Lbl.t := by rw [hT]; rfl
  have hk : κ ≠ [] := by
    rintro rfl
    have h1 : (if ε then (g j)⁻¹ else g j) = 1 := by rw [← hκ, List.prod_nil]
    split_ifs at h1
    · exact hg1 j (inv_eq_one.1 h1)
    · exact hg1 j h1
  rw [← List.rotate_mod, hcw] at hr'
  set r' := r % (κ.map Lbl.k ++ T.map Lbl.t).length
  have hlt : r' < κ.length + T.length := by
    have : 0 < (κ.map Lbl.k ++ T.map Lbl.t).length := by
      simp; exact Or.inl (List.length_pos_of_ne_nil hk)
    have h2 := Nat.mod_lt r this
    simpa [r'] using h2
  by_cases hr1 : r' < κ.length
  · rw [rot_app_left _ _ (by simp; omega)] at hr'
    obtain ⟨y, κ', hy⟩ : ∃ y κ', κ.drop r' = y :: κ' := by
      cases hh : κ.drop r' with
      | nil => simp [List.drop_eq_nil_iff] at hh; omega
      | cons y κ' => exact ⟨y, κ', rfl⟩
    rw [← List.map_drop, hy] at hr'
    simp at hr'
  · rw [rot_app_right _ _ (by simp; omega) (by simp; omega)] at hr'
    simp only [List.length_map] at hr'
    rw [← List.map_drop, ← List.map_take] at hr'
    obtain ⟨a, T', ha⟩ : ∃ a T', T.drop (r' - κ.length) = a :: T' := by
      cases hh : T.drop (r' - κ.length) with
      | nil => simp [List.drop_eq_nil_iff] at hh; omega
      | cons a T' => exact ⟨a, T', rfl⟩
    rw [ha] at hr'
    have hTc : (T.drop (r' - κ.length)).IsChain (· ≠ ·) := hTred.drop _
    rw [ha] at hTc
    cases T' with
    | nil =>
      obtain ⟨y, κ', rfl⟩ : ∃ y κ', κ = y :: κ' := by
        cases κ with
        | nil => exact absurd rfl hk
        | cons y κ' => exact ⟨y, κ', rfl⟩
      simp at hr'
    | cons b T'' =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Lbl.t.injEq] at hr'
      rw [List.isChain_cons_cons] at hTc
      exact hTc.1 (hr'.1.trans hr'.2.1.symm)

/-- Faces of a map obtained by removing an edge from one face: the classification used for `Inv`. -/
theorem inv_of_remove {D : Diag E (Lbl K)} (hI : Inv Lbl.inv (Good' h g) D D.o) {φ' : Perm (E × Bool)}
    (he' : Euler φ') {a : E × Bool} (hga : ghost φ' a)
    (hkeep : ∀ z C, Cyc D.φ z C → a ∉ z :: C → rev a ∉ z :: C → Cyc φ' z C)
    {x : E × Bool} {X : List (E × Bool)} (hnew : Cyc φ' x X) (hgood : Good' h g ((x :: X).map D.lab))
    (hcov : ∀ w, w ∉ x :: X → w ≠ a → w ≠ rev a → ∀ C, Cyc D.φ w C → a ∉ w :: C ∧ rev a ∉ w :: C)
    (ho : D.o ∉ x :: X) (hoa : D.o ≠ a) (hora : D.o ≠ rev a) :
    Inv Lbl.inv (Good' h g) ⟨φ', D.lab, D.o⟩ D.o := by
  refine ⟨he', hI.2.1, fun z C hz hzg hzo _ => ?_⟩
  simp only at hz hzg hzo ⊢
  by_cases hzx : z ∈ x :: X
  · exact good'_rot _ _ ((hnew.isRotated_of_mem hzx hz).map D.lab).symm hgood
  · have hza : z ≠ a := fun e => hzg (e ▸ hga)
    have hzra : z ≠ rev a := fun e => hzg (e ▸ hga.rev_ghost)
    obtain ⟨C₀, h0⟩ := exists_cyc D.φ z
    obtain ⟨h1, h2⟩ := hcov z hzx hza hzra C₀ h0
    have hC : C = C₀ := hz.unique (hkeep z C₀ h0 h1 h2)
    rw [hC]
    obtain ⟨Ωo, hΩo⟩ := exists_cyc D.φ D.o
    obtain ⟨h3, h4⟩ := hcov D.o ho hoa hora Ωo hΩo
    have hΩo' := hkeep D.o Ωo hΩo h3 h4
    refine hI.2.2 z C₀ h0 (fun hgz => hzg ?_) (fun hs => hzo ?_) (fun hs => hzo ?_)
    · have := hkeep z [rev z] hgz.cyc (by rwa [h0.unique hgz.cyc] at h1)
        (by rwa [h0.unique hgz.cyc] at h2)
      exact this.ghost
    · exact (hΩo'.sameCycle_iff).2 ((hΩo.sameCycle_iff).1 hs)
    · exact (hΩo'.sameCycle_iff).2 ((hΩo.sameCycle_iff).1 hs)

theorem live_remove {φ φ' : Perm (E × Bool)} {a : E × Bool} (hga : ghost φ' a) (hla : ¬ ghost φ a)
    (hkeep : ∀ z C, Cyc φ z C → a ∉ z :: C → rev a ∉ z :: C → Cyc φ' z C) : live φ' + 2 ≤ live φ := by
  refine live_add_two (fun w hw => ?_) hga hla
  have hwa : a ∉ w :: [rev w] := by
    intro h
    exact hla ((ghost_comp (compSetoid_of_sameCycle ((hw.cyc.sameCycle_iff).2 h))).1 hw)
  have hwra : rev a ∉ w :: [rev w] := by
    intro h
    exact hla ((ghost_iff_rev a).2
      ((ghost_comp (compSetoid_of_sameCycle ((hw.cyc.sameCycle_iff).2 h))).1 hw))
  exact (hkeep w [rev w] hw.cyc hwa hwra).ghost

/-- **A vertex of degree one** (a spur) is removed. -/
theorem move_leaf (hn : ∀ j, 0 < (h j).length) (hred : ∀ j, (h j).IsChain (· ≠ ·))
    (hg1 : ∀ j, g j ≠ 1) {D : Diag E (Lbl K)} (hV : Valid h g D)
    (hOK : ∀ d, D.φ.SameCycle D.o d → (D.lab d).sym = none)
    (hrel : ∀ z C, Cyc D.φ z C → ¬ ghost D.φ z → ¬ D.φ.SameCycle D.o z →
      RelGood h g ((z :: C).map D.lab))
    {d : E × Bool} (hd : ¬ ghost D.φ d) (hσ : D.φ (rev d) = d) :
    ∃ D' : Diag E (Lbl K), Valid h g D' ∧ live D'.φ < live D.φ := by
  obtain ⟨hI, Ω, hΩ, k, hk, hval⟩ := hV
  have hlab : ∀ w, D.lab (rev w) = Lbl.inv (D.lab w) := hI.2.1
  have hrd : ¬ ghost D.φ (rev d) := fun h' => hd ((ghost_iff_rev d).2 h')
  obtain ⟨F, hF⟩ := exists_cyc D.φ (rev d)
  obtain ⟨R, rfl⟩ : ∃ R, F = d :: R := by
    cases F with
    | nil => exact absurd (hF.apply_self.symm.trans hσ) (rev_ne d)
    | cons x R => exact ⟨R, by rw [← hF.apply_head, hσ]⟩
  have hRne : R ≠ [] := by
    rintro rfl
    exact hrd ⟨by rw [hσ, rev_rev], by rw [rev_rev]; simpa using hF.chain_last.2⟩
  by_cases hout : D.φ.SameCycle D.o (rev d)
  · -- a spur of the outer face
    have hmem : rev d ∈ D.o :: Ω := (hΩ.sameCycle_iff).1 hout
    have hK : ∀ a ∈ (D.o :: Ω).map D.lab, a.sym = none := by
      intro a ha
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ha
      exact hOK w ((hΩ.sameCycle_iff).2 hw)
    obtain ⟨Ωb, hΩb, k', hk', hvalb⟩ := rebase hΩ hval hk hK hmem
    have hb := hΩb.unique hF
    subst hb
    set D₁ : Diag E (Lbl K) := ⟨D.φ, D.lab, rev d⟩
    have hI₁ : Inv Lbl.inv (Good' h g) D₁ D₁.o := inv_change_o hI hout
    obtain ⟨D', hlab', hI', hlive, Ω', hΩ', hmap⟩ := outer_fold (D := D₁) hI₁ (DP := []) (DS := R)
      (d₁ := rev d) (d₂ := d) hF rfl (by show D.lab d = _; rw [hlab, Lbl.inv_inv]) (by simpa using hRne)
    refine ⟨D', ⟨hI', Ω', hΩ', k', hk', ?_⟩, by simp only [D₁] at hlive; omega⟩
    rw [hlab', hmap]
    simp only [List.nil_append]
    rw [← hvalb, List.map_cons, List.map_cons, val_cons, val_cons, hlab, lev_inv, ← mul_assoc,
      inv_mul_cancel, one_mul]
  · -- a spur inside a relator face
    have hr := hrel (rev d) (d :: R) hF hrd hout
    have hdK : (D.lab d).sym = none := by
      cases hc : D.lab d with
      | k y => rfl
      | t i =>
        exfalso
        rw [List.map_cons, List.map_cons, hlab, hc] at hr
        exact relGood_no_tt hred hg1 hr
    obtain ⟨φ', he', hga, hkeep, -, hsame⟩ := removeEdge_spec d hI.1
    have hFd : Cyc D.φ d (R ++ [rev d]) := by
      have := hF.rotate (A := []) (y := d) (B := R); simpa using this
    obtain ⟨x, X, hxX⟩ : ∃ x X, R = x :: X := by
      cases R with
      | nil => exact absurd rfl hRne
      | cons x X => exact ⟨x, X, rfl⟩
    have hnew : Cyc φ' x X := hsame R [] (by simpa using hFd) x X (by simp [hxX])
    have hgood : Good' h g ((x :: X).map D.lab) := by
      left
      rw [← hxX]
      have := relGood_replace hn (Q := [D.lab (rev d), D.lab d]) (Q' := []) (S := R.map D.lab)
        (by simpa using hr) (by simp)
        (by intro a ha; simp at ha; rcases ha with rfl | rfl
            · rw [hlab, Lbl.sym_inv]; exact hdK
            · exact hdK)
        (by simp)
        (by
          rw [hlab]
          cases hc : D.lab d with
          | k y => simp [kval, Lbl.inv]
          | t i => rw [hc] at hdK; simp at hdK)
      simpa using this
    have hnd := hF.nodup
    have hcov : ∀ w, w ∉ x :: X → w ≠ d → w ≠ rev d → ∀ C, Cyc D.φ w C →
        d ∉ w :: C ∧ rev d ∉ w :: C := by
      intro w hw hwd hwr C hC
      have hwF : ¬ D.φ.SameCycle (rev d) w := by
        intro hs
        have := (hF.sameCycle_iff).1 hs
        simp only [List.mem_cons] at this
        rcases this with h1 | h1 | h1
        · exact hwr h1
        · exact hwd h1
        · exact hw (hxX ▸ h1)
      refine ⟨fun h1 => hwF ?_, fun h1 => hwF ?_⟩
      · exact (((hF.sameCycle_iff).2 (show d ∈ rev d :: d :: R by simp)).trans
          ((hC.sameCycle_iff).2 h1).symm)
      · exact ((hC.sameCycle_iff).2 h1).symm
    have hoX : D.o ∉ x :: X := fun h1 => hout ((hF.sameCycle_iff).2 (by rw [hxX]; simp [h1])).symm
    have hod : D.o ≠ d := fun h1 => hout (h1 ▸ ((hF.sameCycle_iff).2
      (show d ∈ rev d :: d :: R by simp)).symm)
    have hord : D.o ≠ rev d := fun h1 => hout (h1 ▸ Perm.SameCycle.refl _ _)
    have hI' := inv_of_remove hI he' hga hkeep hnew hgood hcov hoX hod hord
    refine ⟨⟨φ', D.lab, D.o⟩, ⟨hI', Ω, ?_, k, hk, hval⟩, ?_⟩
    · obtain ⟨h1, h2⟩ := hcov D.o hoX hod hord Ω hΩ
      exact hkeep D.o Ω hΩ h1 h2
    · have := live_remove hga hd hkeep; simp only; omega

/-! ### A vertex of degree two inside a `K`-run -/

/-- Relabeling the edge of `d` by `k y`. -/
def relab (lab : E × Bool → Lbl K) (d : E × Bool) (y : K) (w : E × Bool) : Lbl K :=
  if w = d then Lbl.k y else if w = rev d then Lbl.k y⁻¹ else lab w

theorem relab_compat {lab : E × Bool → Lbl K} (hlab : ∀ w, lab (rev w) = Lbl.inv (lab w))
    (d : E × Bool) (y : K) (w : E × Bool) : relab lab d y (rev w) = Lbl.inv (relab lab d y w) := by
  unfold relab
  by_cases h1 : w = d
  · subst h1; simp [rev_ne, Ne.symm (rev_ne w)]
  · by_cases h2 : w = rev d
    · subst h2; simp [rev_ne, Ne.symm (rev_ne d)]
    · have h3 : rev w ≠ d := fun e => h2 (by rw [← e, rev_rev])
      have h4 : rev w ≠ rev d := fun e => h1 (by rw [← rev_rev w, e, rev_rev])
      simp [h1, h2, h3, h4, hlab]

theorem relab_of_ne {lab : E × Bool → Lbl K} {d : E × Bool} {y : K} {w : E × Bool} (h1 : w ≠ d)
    (h2 : w ≠ rev d) : relab lab d y w = lab w := by simp [relab, h1, h2]

theorem map_relab_of_not_mem {lab : E × Bool → Lbl K} {d : E × Bool} {y : K} {l : List (E × Bool)}
    (h1 : d ∉ l) (h2 : rev d ∉ l) : l.map (relab lab d y) = l.map lab :=
  List.map_congr_left fun w hw => relab_of_ne (fun e => h1 (e ▸ hw)) (fun e => h2 (e ▸ hw))

theorem inv_of_classify {D D' : Diag E (Lbl K)} (hI : Inv Lbl.inv (Good' h g) D D.o)
    (he' : Euler D'.φ) (hlab' : ∀ w, D'.lab (rev w) = Lbl.inv (D'.lab w))
    (hcls : ∀ z C, Cyc D'.φ z C → ¬ ghost D'.φ z → ¬ D'.φ.SameCycle D'.o z →
      Good' h g ((z :: C).map D'.lab) ∨ (Cyc D.φ z C ∧ ¬ ghost D.φ z ∧ ¬ D.φ.SameCycle D.o z ∧
        (z :: C).map D'.lab = (z :: C).map D.lab)) :
    Inv Lbl.inv (Good' h g) D' D'.o := by
  refine ⟨he', hlab', fun z C hz hzg hzo _ => ?_⟩
  rcases hcls z C hz hzg hzo with h1 | ⟨h0, h2, h3, h4⟩
  · exact h1
  · rw [h4]; exact hI.2.2 z C h0 h2 h3 h3

theorem deg_eq_one_of_fixed {φ : Perm (E × Bool)} {v : E × Bool} (h : (φ * rev : Perm (E × Bool)) v = v) :
    deg φ v = 1 := by
  classical
  have : cls (Perm.SameCycle.setoid (φ * rev)) v = {v} := by
    ext w; rw [mem_cls, Finset.mem_singleton]
    constructor
    · intro hw
      change (φ * rev).SameCycle v w at hw
      obtain ⟨n, rfl⟩ := hw.exists_nat_pow_eq
      clear hw
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Perm.mul_apply, ih, h]
    · rintro rfl; exact Perm.SameCycle.refl _ _
  unfold deg; rw [this, Finset.card_singleton]

theorem relGood_two_le (hn : ∀ j, 0 < (h j).length) (hg1 : ∀ j, g j ≠ 1) {l : List (Lbl K)}
    (hg : RelGood h g l) : 2 ≤ l.length := by
  obtain ⟨j, ε, κ, hκ, hr⟩ := hg
  obtain ⟨r, hk, -, hw⟩ := reading_data_of hg1 hκ hr
  have := congrArg List.length hw
  simp [length_word] at this
  have := hn j
  omega

/-- **A vertex of degree two between two consecutive `K`-darts** of a relator face is removed. -/
theorem move_kk (hn : ∀ j, 0 < (h j).length) (hg1 : ∀ j, g j ≠ 1) {D : Diag E (Lbl K)}
    (hV : Valid h g D) (hOK : ∀ d, D.φ.SameCycle D.o d → (D.lab d).sym = none)
    (hrel : ∀ z C, Cyc D.φ z C → ¬ ghost D.φ z → ¬ D.φ.SameCycle D.o z →
      RelGood h g ((z :: C).map D.lab))
    {d₁ : E × Bool} (hd₁ : ¬ ghost D.φ d₁) (ho₁ : ¬ D.φ.SameCycle D.o d₁)
    (hK₁ : (D.lab d₁).sym = none) (hK₂ : (D.lab (D.φ d₁)).sym = none) (hdeg : deg D.φ (rev d₁) = 2) :
    ∃ D' : Diag E (Lbl K), Valid h g D' ∧ live D'.φ < live D.φ := by
  obtain ⟨hI, Ω, hΩ, k, hk, hval⟩ := hV
  have hlab : ∀ w, D.lab (rev w) = Lbl.inv (D.lab w) := hI.2.1
  obtain ⟨d₂, hd₂⟩ : ∃ d₂, d₂ = D.φ d₁ := ⟨_, rfl⟩
  have hrun : D.φ (rev d₂) = rev d₁ := by rw [hd₂]; exact run_step hdeg
  rw [← hd₂] at hK₂
  obtain ⟨y₁, hy₁⟩ : ∃ y₁, D.lab d₁ = Lbl.k y₁ := by
    cases hc : D.lab d₁ with
    | k y => exact ⟨y, rfl⟩
    | t i => rw [hc] at hK₁; simp at hK₁
  obtain ⟨y₂, hy₂⟩ : ∃ y₂, D.lab d₂ = Lbl.k y₂ := by
    cases hc : D.lab d₂ with
    | k y => exact ⟨y, rfl⟩
    | t i => rw [hc] at hK₂; simp at hK₂
  -- the face `f` of `d₁`
  obtain ⟨F₀, hF₀⟩ := exists_cyc D.φ d₁
  have hfR := hrel d₁ F₀ hF₀ hd₁ ho₁
  obtain ⟨R, rfl⟩ : ∃ R, F₀ = d₂ :: R := by
    cases F₀ with
    | nil => have := relGood_two_le hn hg1 hfR; simp at this
    | cons x R => exact ⟨R, by rw [← hF₀.apply_head, hd₂]⟩
  have hF := hF₀
  have hnd := hF.nodup
  have hd₁₂ : d₁ ≠ d₂ := fun e => (List.nodup_cons.1 hnd).1 (e ▸ List.mem_cons_self)
  have hd₂r : d₂ ≠ rev d₁ := by
    intro e
    have hfix : (D.φ * rev : Perm (E × Bool)) (rev d₁) = rev d₁ := by
      show D.φ (rev (rev d₁)) = rev d₁; rw [rev_rev, ← hd₂, e]
    rw [deg_eq_one_of_fixed hfix] at hdeg; omega
  -- the face `g` of `rev d₂`
  obtain ⟨G₀, hG₀⟩ := exists_cyc D.φ (rev d₂)
  obtain ⟨R', rfl⟩ : ∃ R', G₀ = rev d₁ :: R' := by
    cases G₀ with
    | nil =>
      exfalso; have := hG₀.apply_self; rw [hrun] at this
      exact hd₁₂ (by rw [← rev_rev d₁, this, rev_rev])
    | cons x R' => exact ⟨R', by rw [← hG₀.apply_head, hrun]⟩
  have hG := hG₀
  have hndG := hG.nodup
  set y := y₁ * y₂ with hy
  have hlab' := relab_compat hlab d₁ y
  have hlr₁ : D.lab (rev d₁) = Lbl.k y₁⁻¹ := by rw [hlab, hy₁]; rfl
  have hlr₂ : D.lab (rev d₂) = Lbl.k y₂⁻¹ := by rw [hlab, hy₂]; rfl
  obtain ⟨φ', he', hga, hkeep, hdiff, hsame⟩ := removeEdge_spec d₂ hI.1
  have hlive := live_remove hga (fun h' => hd₁ ((ghost_comp (compSetoid_of_sameCycle
    ((hF.sameCycle_iff).2 (show d₂ ∈ d₁ :: d₂ :: R by simp)))).2 h')) hkeep
  have hfR' : RelGood h g ([Lbl.k y₁, Lbl.k y₂] ++ R.map D.lab) := by
    simpa [hy₁, hy₂] using hfR
  have hkv : ∀ a b : K, kval [Lbl.k a, Lbl.k b] = a * b := fun a b => by simp [kval]
  have hrd₁g : D.φ.SameCycle (rev d₂) (rev d₁) := (hG.sameCycle_iff).2 (by simp)
  -- old faces away from the modified darts
  have hold : ∀ z C, Cyc φ' z C → ¬ ghost φ' z → ¬ D.φ.SameCycle d₁ z →
      ¬ D.φ.SameCycle (rev d₂) z →
      Cyc D.φ z C ∧ ¬ ghost D.φ z ∧ (z :: C).map (relab D.lab d₁ y) = (z :: C).map D.lab := by
    intro z C hz hzg h1 h2
    obtain ⟨C₀, h0⟩ := exists_cyc D.φ z
    have hn1 : ∀ w ∈ z :: C₀, ¬ D.φ.SameCycle d₁ w := fun w hw hs =>
      h1 (hs.trans ((h0.sameCycle_iff).2 hw).symm)
    have hn2 : ∀ w ∈ z :: C₀, ¬ D.φ.SameCycle (rev d₂) w := fun w hw hs =>
      h2 (hs.trans ((h0.sameCycle_iff).2 hw).symm)
    have hd₂z : d₂ ∉ z :: C₀ := fun h => hn1 d₂ h ⟨1, by simp [hd₂]⟩
    have hrd₂z : rev d₂ ∉ z :: C₀ := fun h => hn2 _ h (Perm.SameCycle.refl _ _)
    have hd₁z : d₁ ∉ z :: C₀ := fun h => hn1 d₁ h (Perm.SameCycle.refl _ _)
    have hrd₁z : rev d₁ ∉ z :: C₀ := fun h => hn2 _ h hrd₁g
    have hC : C = C₀ := hz.unique (hkeep z C₀ h0 hd₂z hrd₂z)
    subst hC
    refine ⟨h0, fun hgz => hzg ?_, map_relab_of_not_mem hd₁z hrd₁z⟩
    have hc := h0.unique hgz.cyc
    rw [hc] at hd₂z hrd₂z
    exact (hkeep z [rev z] hgz.cyc hd₂z hrd₂z).ghost
  have hfd₁ : ∀ w, D.φ.SameCycle d₁ w ↔ w ∈ d₁ :: d₂ :: R := fun w => hF.sameCycle_iff
  have hgd₂ : ∀ w, D.φ.SameCycle (rev d₂) w ↔ w ∈ rev d₂ :: rev d₁ :: R' := fun w => hG.sameCycle_iff
  have hFd₂ : Cyc D.φ d₂ (R ++ [d₁]) := by
    have := hF.rotate (A := []) (y := d₂) (B := R); simpa using this
  by_cases hfg : rev d₂ ∈ d₁ :: d₂ :: R
  · -- the same face on both sides: two replacements
    have hfgs : D.φ.SameCycle d₁ (rev d₂) := (hfd₁ _).2 hfg
    have hR : rev d₂ ∈ R := by
      simp only [List.mem_cons] at hfg
      rcases hfg with h1 | h1 | h1
      · exact absurd (by rw [← h1, rev_rev]) hd₂r
      · exact absurd h1 (rev_ne d₂)
      · exact h1
    obtain ⟨M, R₂, hMR⟩ := List.append_of_mem hR
    subst hMR
    obtain ⟨R₃, hR₃⟩ : ∃ R₃, R₂ = rev d₁ :: R₃ := by
      have hc : Cyc D.φ (rev d₂) (R₂ ++ d₁ :: d₂ :: M) := by
        have := hF.rotate (A := d₂ :: M) (y := rev d₂) (B := R₂); simpa using this
      cases R₂ with
      | nil =>
        exfalso; have := hc.apply_head; rw [hrun] at this
        exact rev_ne d₁ (by simpa using this)
      | cons x R₃ => exact ⟨R₃, by rw [← hc.apply_head, hrun]⟩
    subst hR₃
    have hc2 : Cyc D.φ d₂ (M ++ rev d₂ :: (rev d₁ :: R₃ ++ [d₁])) := by
      have := hF.rotate (A := []) (y := d₂) (B := M ++ rev d₂ :: rev d₁ :: R₃); simpa using this
    have hnew : Cyc φ' (rev d₁) (R₃ ++ [d₁] ++ M) :=
      hsame M (rev d₁ :: R₃ ++ [d₁]) hc2 (rev d₁) (R₃ ++ [d₁] ++ M) (by simp)
    -- the labels of the new face
    have hnd' := hF.nodup
    have hM1 : d₁ ∉ M ∧ rev d₁ ∉ M ∧ d₁ ∉ R₃ ∧ rev d₁ ∉ R₃ := by
      have hA := (List.nodup_cons.1 hnd').1
      have hB' := List.nodup_middle.1
        (show (((d₁ :: d₂ :: M) ++ [rev d₂]) ++ rev d₁ :: R₃).Nodup by simpa using hnd')
      have hB := (List.nodup_cons.1 hB').1
      exact ⟨fun h => hA (by simp [h]), fun h => hB (by simp [h]), fun h => hA (by simp [h]),
        fun h => hB (by simp [h])⟩
    have hmapM : M.map (relab D.lab d₁ y) = M.map D.lab := map_relab_of_not_mem hM1.1 hM1.2.1
    have hmapR : R₃.map (relab D.lab d₁ y) = R₃.map D.lab := map_relab_of_not_mem hM1.2.2.1 hM1.2.2.2
    have hrel1 : relab D.lab d₁ y d₁ = Lbl.k y := by simp [relab]
    have hrel2 : relab D.lab d₁ y (rev d₁) = Lbl.k y⁻¹ := by simp [relab, rev_ne]
    have hreading : (rev d₁ :: (R₃ ++ [d₁] ++ M)).map (relab D.lab d₁ y) =
        [Lbl.k y⁻¹] ++ (R₃.map D.lab ++ [Lbl.k y] ++ M.map D.lab) := by
      simp only [List.map_cons, List.map_append, hrel1, hrel2, hmapM, hmapR, List.map_nil]; simp
    have hgood : Good' h g ((rev d₁ :: (R₃ ++ [d₁] ++ M)).map (relab D.lab d₁ y)) := by
      left
      rw [hreading]
      have h0 : RelGood h g ([Lbl.k y₁, Lbl.k y₂] ++ (M.map D.lab ++ [Lbl.k y₂⁻¹, Lbl.k y₁⁻¹] ++
          R₃.map D.lab)) := by
        have := hfR'; simp only [List.map_append, List.map_cons, hlr₁, hlr₂] at this; simpa using this
      have h1 := relGood_replace hn h0 (Q' := [Lbl.k y]) (by simp) (by simp) (by simp)
        (by rw [hkv]; simp [kval, hy])
      have h2 : RelGood h g ([Lbl.k y₂⁻¹, Lbl.k y₁⁻¹] ++ (R₃.map D.lab ++ ([Lbl.k y] ++ M.map D.lab))) := by
        refine h1.rotated ?_
        have := List.isRotated_append (l := [Lbl.k y] ++ M.map D.lab)
          (l' := [Lbl.k y₂⁻¹, Lbl.k y₁⁻¹] ++ R₃.map D.lab)
        simpa [List.append_assoc] using this
      have h3 := relGood_replace hn h2 (Q' := [Lbl.k y⁻¹]) (by simp) (by simp) (by simp)
        (by rw [hkv]; simp [kval, hy, mul_inv_rev])
      simpa [List.append_assoc] using h3
    have hoF : ∀ w ∈ D.o :: Ω, ¬ D.φ.SameCycle d₁ w := fun w hw hs =>
      ho₁ (((hΩ.sameCycle_iff).2 hw).trans hs.symm)
    have hΩ' : Cyc φ' D.o Ω := hkeep D.o Ω hΩ (fun h' => hoF d₂ h' ((hfd₁ _).2 (by simp)))
      (fun h' => hoF _ h' hfgs)
    have hlabO : (D.o :: Ω).map (relab D.lab d₁ y) = (D.o :: Ω).map D.lab :=
      map_relab_of_not_mem (fun h' => hoF d₁ h' (Perm.SameCycle.refl _ _))
        (fun h' => hoF _ h' (hfgs.trans hrd₁g))
    have hvalO : val ((D.o :: Ω).map (relab D.lab d₁ y)) = ofK k := by rw [hlabO]; exact hval
    refine ⟨⟨φ', relab D.lab d₁ y, D.o⟩, ⟨?_, Ω, hΩ', k, hk, hvalO⟩, by simp only; omega⟩
    refine inv_of_classify hI he' hlab' fun z C hz hzg hzo => ?_
    simp only at hz hzg hzo ⊢
    by_cases hz1 : D.φ.SameCycle d₁ z
    · left
      have hzF := (hfd₁ z).1 hz1
      have hz2 : z ≠ d₂ := fun e => hzg (e ▸ hga)
      have hz3 : z ≠ rev d₂ := fun e => hzg (e ▸ hga.rev_ghost)
      have hmem : z ∈ rev d₁ :: (R₃ ++ [d₁] ++ M) := by
        simp only [List.mem_cons, List.mem_append, List.mem_singleton] at hzF ⊢
        tauto
      exact good'_rot _ _ ((hnew.isRotated_of_mem hmem hz).map _).symm hgood
    · have hz2 : ¬ D.φ.SameCycle (rev d₂) z := fun hs => hz1 (hfgs.trans hs)
      obtain ⟨h0, h1, h2⟩ := hold z C hz hzg hz1 hz2
      refine Or.inr ⟨h0, h1, fun hs => hzo ?_, h2⟩
      exact (hΩ'.sameCycle_iff).2 ((hΩ.sameCycle_iff).1 hs)
  · -- different faces on the two sides
    have hfg' : ¬ D.φ.SameCycle d₁ (rev d₂) := fun hs => hfg ((hfd₁ _).1 hs)
    have hrd₁f : rev d₁ ∉ d₁ :: d₂ :: R := fun h' => hfg' (((hfd₁ _).2 h').trans hrd₁g.symm)
    have hd₁g : d₁ ∉ rev d₂ :: rev d₁ :: R' := fun h' => hfg' ((hgd₂ _).2 h').symm
    obtain ⟨hAx, hBy⟩ := hdiff (R ++ [d₁]) (rev d₁ :: R') hFd₂ hG (fun h' => hfg (by
      simp only [List.mem_append, List.mem_singleton, List.mem_cons] at h' ⊢; tauto))
    obtain ⟨x, X, hxX⟩ : ∃ x X, R ++ [d₁] = x :: X := by
      cases R with
      | nil => exact ⟨d₁, [], rfl⟩
      | cons x X => exact ⟨x, X ++ [d₁], rfl⟩
    have hnewf : Cyc φ' d₁ R := by
      have := (hAx x X hxX).of_append' (U := R) (W := []) (by rw [← hxX])
      simpa using this
    have hnewg : Cyc φ' (rev d₁) R' := hBy (rev d₁) R' rfl
    have hd₁R : d₁ ∉ R := fun h' => (List.nodup_cons.1 hnd).1 (List.mem_cons_of_mem _ h')
    have hRl : R.map (relab D.lab d₁ y) = R.map D.lab :=
      map_relab_of_not_mem hd₁R (fun h' => hrd₁f (by simp [h']))
    have hR'l : R'.map (relab D.lab d₁ y) = R'.map D.lab :=
      map_relab_of_not_mem (fun h' => hd₁g (by simp [h']))
        (fun h' => (List.nodup_cons.1 (List.nodup_cons.1 hndG).2).1 h')
    have hrel1 : relab D.lab d₁ y d₁ = Lbl.k y := by simp [relab]
    have hrel2 : relab D.lab d₁ y (rev d₁) = Lbl.k y⁻¹ := by simp [relab, rev_ne]
    have hgoodf : Good' h g ((d₁ :: R).map (relab D.lab d₁ y)) := by
      left
      rw [List.map_cons, hrel1, hRl]
      have := relGood_replace hn hfR' (Q' := [Lbl.k y]) (by simp) (by simp) (by simp)
        (by rw [hkv]; simp [kval, hy])
      simpa using this
    have hlive' : ∀ φ'' : Perm (E × Bool), φ'' = φ' → live φ'' < live D.φ := by
      intro φ'' e; subst e; omega
    by_cases hgo : D.φ.SameCycle D.o (rev d₂)
    · -- `g` is the outer face
      have hK : ∀ a ∈ (D.o :: Ω).map D.lab, a.sym = none := by
        intro a ha
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ha
        exact hOK w ((hΩ.sameCycle_iff).2 hw)
      obtain ⟨Ωb, hΩb, k', hk', hvalb⟩ := rebase hΩ hval hk hK ((hΩ.sameCycle_iff).1 hgo)
      have hb := hΩb.unique hG
      subst hb
      have hvalg : val ((rev d₁ :: R').map (relab D.lab d₁ y)) = ofK k' := by
        rw [← hvalb, List.map_cons, hrel2, hR'l, List.map_cons, List.map_cons, hlr₁, hlr₂, val_cons,
          val_cons, val_cons, ← mul_assoc]
        congr 1
        simp only [lev, ← map_mul, hy, mul_inv_rev]
      refine ⟨⟨φ', relab D.lab d₁ y, rev d₁⟩, ⟨?_, R', hnewg, k', hk', hvalg⟩, hlive' _ rfl⟩
      refine inv_of_classify hI he' hlab' fun z C hz hzg hzo => ?_
      simp only at hz hzg hzo ⊢
      by_cases hz1 : D.φ.SameCycle d₁ z
      · left
        have hzF := (hfd₁ z).1 hz1
        have hz2 : z ≠ d₂ := fun e => hzg (e ▸ hga)
        have hmem : z ∈ d₁ :: R := by
          simp only [List.mem_cons] at hzF ⊢; tauto
        exact good'_rot _ _ ((hnewf.isRotated_of_mem hmem hz).map _).symm hgoodf
      · by_cases hz2 : D.φ.SameCycle (rev d₂) z
        · exfalso
          have hzG := (hgd₂ z).1 hz2
          have hz3 : z ≠ rev d₂ := fun e => hzg (e ▸ hga.rev_ghost)
          have hmem : z ∈ rev d₁ :: R' := by
            simp only [List.mem_cons] at hzG ⊢; tauto
          exact hzo ((hnewg.sameCycle_iff).2 hmem)
        · obtain ⟨h0, h1, h2⟩ := hold z C hz hzg hz1 hz2
          exact Or.inr ⟨h0, h1, fun hs => hz2 (hgo.symm.trans hs), h2⟩
    · -- `g` is a relator face
      have hrd₂ : ¬ ghost D.φ (rev d₂) := fun h' => hd₁ ((ghost_comp (compSetoid_of_sameCycle
        ((hF.sameCycle_iff).2 (show d₂ ∈ d₁ :: d₂ :: R by simp)))).2 ((ghost_iff_rev d₂).2 h'))
      have hgR := hrel (rev d₂) (rev d₁ :: R') hG hrd₂ hgo
      have hgoodg : Good' h g ((rev d₁ :: R').map (relab D.lab d₁ y)) := by
        left
        rw [List.map_cons, hrel2, hR'l]
        have h0 : RelGood h g ([Lbl.k y₂⁻¹, Lbl.k y₁⁻¹] ++ R'.map D.lab) := by
          simpa [hlr₁, hlr₂] using hgR
        have := relGood_replace hn h0 (Q' := [Lbl.k y⁻¹]) (by simp) (by simp) (by simp)
          (by rw [hkv]; simp [kval, hy, mul_inv_rev])
        simpa using this
      have hoF : ∀ w ∈ D.o :: Ω, ¬ D.φ.SameCycle d₁ w ∧ ¬ D.φ.SameCycle (rev d₂) w := fun w hw =>
        ⟨fun hs => ho₁ (((hΩ.sameCycle_iff).2 hw).trans hs.symm),
          fun hs => hgo (((hΩ.sameCycle_iff).2 hw).trans hs.symm)⟩
      have hΩ' : Cyc φ' D.o Ω := hkeep D.o Ω hΩ
        (fun h' => (hoF d₂ h').1 ((hfd₁ _).2 (by simp))) (fun h' => (hoF _ h').2 (Perm.SameCycle.refl _ _))
      have hlabO : (D.o :: Ω).map (relab D.lab d₁ y) = (D.o :: Ω).map D.lab :=
        map_relab_of_not_mem (fun h' => (hoF d₁ h').1 (Perm.SameCycle.refl _ _))
          (fun h' => (hoF _ h').2 hrd₁g)
      have hvalO : val ((D.o :: Ω).map (relab D.lab d₁ y)) = ofK k := by rw [hlabO]; exact hval
      refine ⟨⟨φ', relab D.lab d₁ y, D.o⟩, ⟨?_, Ω, hΩ', k, hk, hvalO⟩, hlive' _ rfl⟩
      refine inv_of_classify hI he' hlab' fun z C hz hzg hzo => ?_
      simp only at hz hzg hzo ⊢
      by_cases hz1 : D.φ.SameCycle d₁ z
      · left
        have hzF := (hfd₁ z).1 hz1
        have hz2 : z ≠ d₂ := fun e => hzg (e ▸ hga)
        have hmem : z ∈ d₁ :: R := by
          simp only [List.mem_cons] at hzF ⊢; tauto
        exact good'_rot _ _ ((hnewf.isRotated_of_mem hmem hz).map _).symm hgoodf
      · by_cases hz2 : D.φ.SameCycle (rev d₂) z
        · left
          have hzG := (hgd₂ z).1 hz2
          have hz3 : z ≠ rev d₂ := fun e => hzg (e ▸ hga.rev_ghost)
          have hmem : z ∈ rev d₁ :: R' := by
            simp only [List.mem_cons] at hzG ⊢; tauto
          exact good'_rot _ _ ((hnewg.isRotated_of_mem hmem hz).map _).symm hgoodg
        · obtain ⟨h0, h1, h2⟩ := hold z C hz hzg hz1 hz2
          exact Or.inr ⟨h0, h1, fun hs => hzo ((hΩ'.sameCycle_iff).2 ((hΩ.sameCycle_iff).1 hs)), h2⟩

/-! ### Trivial faces -/

theorem inv_exempt {D : Diag E (Lbl K)} (hI : Inv Lbl.inv (Good' h g) D D.o) (m : E × Bool) :
    Inv Lbl.inv (Good' h g) D m :=
  ⟨hI.1, hI.2.1, fun z C hz hg ho _ => hI.2.2 z C hz hg ho ho⟩

theorem unexempt {D : Diag E (Lbl K)} {m : E × Bool} (hI : Inv Lbl.inv (Good' h g) D m)
    (hm : ∀ C, Cyc D.φ m C → ¬ ghost D.φ m → Good' h g ((m :: C).map D.lab)) :
    Inv Lbl.inv (Good' h g) D D.o := by
  refine ⟨hI.1, hI.2.1, fun z C hz hzg hzo _ => ?_⟩
  by_cases hmz : D.φ.SameCycle m z
  · obtain ⟨Cm, hCm⟩ := exists_cyc D.φ m
    have hmg : ¬ ghost D.φ m := fun h' => hzg ((ghost_comp (compSetoid_of_sameCycle hmz)).1 h')
    exact good'_rot _ _ ((hCm.isRotated_of_mem ((hCm.sameCycle_iff).1 hmz) hz).map _).symm
      (hm Cm hCm hmg)
  · exact hI.2.2 z C hz hzg hzo hmz

/-- **A letter `t` in a trivial face**: pinch and fold inside the face. -/
theorem move_inner_t {D : Diag E (Lbl K)} (hV : Valid h g D) {z : E × Bool} {ZL : List (E × Bool)}
    (hZ : Cyc D.φ z ZL) (hzg : ¬ ghost D.φ z) (hzo : ¬ D.φ.SameCycle D.o z)
    (hv1 : val ((z :: ZL).map D.lab) = 1) (ht : ∃ i, Lbl.t i ∈ (z :: ZL).map D.lab) :
    ∃ D' : Diag E (Lbl K), Valid h g D' ∧ live D'.φ < live D.φ := by
  obtain ⟨hI, Ω, hΩ, k, hk, hval⟩ := hV
  obtain ⟨P, Y, S, i, hω, hY, hY1⟩ := pattern_of_mem_K (y := 1) (by rw [hv1, map_one]) ht
  obtain ⟨DP, DR, hD1, hDP, hDR⟩ := List.map_eq_append_iff.1 hω
  obtain ⟨d₁, DR', rfl, hd₁, hDR'⟩ := List.map_eq_cons_iff.1 hDR
  obtain ⟨DY, DR'', rfl, hDY, hDR''⟩ := List.map_eq_append_iff.1 hDR'
  obtain ⟨d₂, DS, rfl, hd₂, hDS⟩ := List.map_eq_cons_iff.1 hDR''
  have hlab : D.lab d₂ = Lbl.inv (D.lab d₁) := by rw [hd₁, hd₂]; rfl
  have hzDP : z ∈ DP ++ [d₁] := by
    cases DP with
    | nil => simp only [List.nil_append, List.cons_append, List.cons.injEq] at hD1; simp [hD1.1]
    | cons p DP' => simp only [List.cons_append, List.cons.injEq] at hD1; simp [hD1.1]
  have hIm := inv_exempt hI z
  have hoZ : ∀ w ∈ z :: ZL, ¬ D.φ.SameCycle D.o w := fun w hw hs =>
    hzo (hs.trans ((hZ.sameCycle_iff).2 hw).symm)
  -- optional pinch, giving the face `d₁ :: d₂ :: (DS ++ DP)` (containing `z`)
  obtain ⟨D₁, hlab₁, ho₁, hI₁, hgh, hM, hzM, hO₁⟩ : ∃ D₁ : Diag E (Lbl K), D₁.lab = D.lab ∧
      D₁.o = D.o ∧ Inv Lbl.inv (Good' h g) D₁ z ∧ (∀ w, ghost D.φ w → ghost D₁.φ w) ∧
      Cyc D₁.φ d₁ (d₂ :: (DS ++ DP)) ∧ z ∈ d₁ :: d₂ :: (DS ++ DP) ∧ Cyc D₁.φ D.o Ω := by
    have hzM : z ∈ d₁ :: d₂ :: (DS ++ DP) := by
      simp only [List.mem_append, List.mem_singleton, List.mem_cons] at hzDP ⊢; tauto
    cases DY with
    | nil =>
      refine ⟨D, rfl, rfl, hIm, fun w hw => hw, ?_, hzM, hΩ⟩
      have := hZ.of_append' (y := d₁) (U := DP) (W := d₂ :: DS) (by simpa using hD1)
      simpa using this
    | cons x X =>
      have hD1' : z :: ZL = (DP ++ [d₁]) ++ x :: (X ++ d₂ :: DS) := by rw [hD1]; simp
      have hc : Cyc D.φ x (X ++ d₂ :: (DS ++ DP ++ [d₁])) := by
        have := hZ.of_append' (y := x) (U := DP ++ [d₁]) (W := X ++ d₂ :: DS) hD1'
        simpa using this
      have hnd := hZ.nodup
      rw [hD1'] at hnd
      have hzX : z ∉ x :: X := by
        intro h'
        rw [List.nodup_append] at hnd
        exact hnd.2.2 _ hzDP _ (by simp only [List.mem_cons, List.mem_append] at h' ⊢; tauto) rfl
      have hoX : D.o ∉ x :: X := fun h' => hoZ D.o (by
        rw [hD1']; simp only [List.mem_append, List.mem_cons] at h' ⊢; tauto) (Perm.SameCycle.refl _ _)
      have hzy : z ∈ d₂ :: (DS ++ DP ++ [d₁]) := by
        simp only [List.mem_cons, List.mem_append] at hzDP ⊢; tauto
      have hgood : Good' h g ((x :: X).map D.lab) := by
        right; refine ⟨by simp, ?_⟩; rw [hDY]; exact hY1
      have hxg : ¬ ghost D.φ x := by
        intro hg
        have := hc.unique hg.cyc
        have hl := congrArg List.length this
        simp at hl; omega
      obtain ⟨hI₁, hc₁, -, hgh₁, hkeep₁⟩ := split_face good'_rot hIm hc (Or.inr hzy) hoX hzX hgood hxg
      refine ⟨⟨swap x d₂ * D.φ, D.lab, D.o⟩, rfl, rfl, hI₁, hgh₁, ?_, hzM, ?_⟩
      · have := hc₁.of_append' (y := d₁) (U := d₂ :: (DS ++ DP)) (W := []) (by simp)
        simpa using this
      · refine hkeep₁ D.o Ω hΩ fun h' => hoZ x (by rw [hD1']; simp) ?_
        exact (hΩ.sameCycle_iff).2 h'
  have hzd₁ : D₁.φ.SameCycle z d₁ := ((hM.sameCycle_iff).2 hzM).symm
  have hd₁Z : d₁ ∈ z :: ZL := by rw [hD1]; simp
  have hod₁ : ¬ D₁.φ.SameCycle D₁.o d₁ := by
    intro hs
    rw [ho₁] at hs
    exact hoZ d₁ hd₁Z ((hΩ.sameCycle_iff).2 ((hO₁.sameCycle_iff).1 hs))
  have hd₁g : ¬ ghost D.φ d₁ := fun h' =>
    hzg ((ghost_comp (compSetoid_of_sameCycle ((hZ.sameCycle_iff).2 hd₁Z))).2 h')
  have hvalO : val ((D.o :: Ω).map D₁.lab) = ofK k := by rw [hlab₁]; exact hval
  by_cases hl₁ : ghost D₁.φ d₁
  · -- the remainder is already a ghost
    refine ⟨D₁, ⟨unexempt hI₁ fun C _ hg' => absurd ((ghost_comp (compSetoid_of_sameCycle hzd₁)).2 hl₁)
      hg', Ω, by rw [ho₁]; exact hO₁, k, hk, by rw [ho₁]; exact hvalO⟩, ?_⟩
    have := live_add_two hgh hl₁ hd₁g; omega
  · obtain ⟨φ', hlive, hrest, hold, hInv'⟩ :=
      fold_inner Lbl.inv_inv hI₁ hM hzd₁ hod₁ hl₁ (by rw [hlab₁]; exact hlab)
    have hlive₁ : live D₁.φ ≤ live D.φ := live_le_of_ghost hgh
    have hls : ∀ w, D₁.lab (sub d₂ d₁ w) = D₁.lab w := lab_sub Lbl.inv_inv hI₁ (by rw [hlab₁]; exact hlab)
    have hoM : D.o ∉ d₁ :: d₂ :: (DS ++ DP) := fun h' => hod₁ (by
      rw [ho₁]; exact ((hM.sameCycle_iff).2 h').symm)
    have hΩ' := hold D.o Ω hO₁ (not_mem_of_cyc hM hO₁ hoM)
    have hvP : val ((DS ++ DP).map D.lab) = 1 := by
      have h1 : val (P ++ S) = 1 := by
        rw [← hv1, hω, val_append, val_append, val_cons, val_append, val_cons, hY1, one_mul,
          ← mul_assoc (lev (Lbl.t i)) (lev (Lbl.t i)), lev_tt, one_mul]
      rw [List.map_append, hDS, hDP]
      have h2 : val (S ++ P) = (val P)⁻¹ * val (P ++ S) * val P := by
        rw [val_append, val_append]; group
      rw [h2, h1]; group
    refine ⟨⟨φ', D.lab, sub d₂ d₁ D.o⟩, ⟨?_, Ω.map (sub d₂ d₁), ?_, k, hk, ?_⟩, ?_⟩
    · have hI'' : Inv Lbl.inv (Good' h g) ⟨φ', D₁.lab, sub d₂ d₁ D₁.o⟩
          (((DS ++ DP).head?.map (sub d₂ d₁)).getD (sub d₂ d₁ D₁.o)) := hInv'
      rw [hlab₁, ho₁] at hI''
      have hls' : ∀ w, D.lab (sub d₂ d₁ w) = D.lab w := by rw [← hlab₁]; exact hls
      cases hq : DS ++ DP with
      | nil => rw [hq] at hI''; simpa using hI''
      | cons q Q' =>
        rw [hq] at hI''
        simp only [List.head?_cons, Option.map_some, Option.getD_some] at hI''
        refine unexempt hI'' fun C hC hg' => ?_
        have hR := hrest q Q' hq
        rw [hC.unique hR]
        right
        refine ⟨by simp, ?_⟩
        rw [← List.map_cons, map_lab_map fun w _ => hls' w, ← hq]
        exact hvP
    · exact hΩ'
    · have hls' : ∀ w, D.lab (sub d₂ d₁ w) = D.lab w := by rw [← hlab₁]; exact hls
      show val ((sub d₂ d₁ D.o :: Ω.map (sub d₂ d₁)).map D.lab) = ofK k
      rw [← List.map_cons, map_lab_map fun w _ => hls' w]
      exact hval
    · simp only; omega

/-! ### Absorbing a face across an edge -/

theorem val_allK_eq {l : List (Lbl K)} (hl : ∀ a ∈ l, a.sym = none) : val l = ofK (kval l) := val_of_K hl

/-- Merging two inner faces along the edge of `a` (both non-outer), when the merged reading is good. -/
theorem move_merge_inner {D : Diag E (Lbl K)} (hV : Valid h g D) {a : E × Bool} {X Y : List (E × Bool)}
    (hX : Cyc D.φ a X) (hY : Cyc D.φ (rev a) Y) (hne : ¬ D.φ.SameCycle a (rev a))
    (hoa : ¬ D.φ.SameCycle D.o a) (hoa' : ¬ D.φ.SameCycle D.o (rev a)) (hla : ¬ ghost D.φ a)
    (hgood : X ++ Y ≠ [] → Good' h g ((X ++ Y).map D.lab)) :
    ∃ D' : Diag E (Lbl K), Valid h g D' ∧ live D'.φ < live D.φ := by
  obtain ⟨hI, Ω, hΩ, k, hk, hval⟩ := hV
  obtain ⟨φ₁, hlive, hmerge, houter, hI₁⟩ := deleteEdge_inv hI hX hY hne hoa hoa' hla
  refine ⟨⟨φ₁, D.lab, D.o⟩, ⟨?_, Ω, houter Ω hΩ, k, hk, hval⟩, by simp only; omega⟩
  cases hq : X ++ Y with
  | nil => rw [hq] at hI₁; simpa using hI₁
  | cons z Z =>
    rw [hq] at hI₁
    simp only [List.head?_cons, Option.getD_some] at hI₁
    refine unexempt hI₁ fun C hC _ => ?_
    rw [hC.unique (hmerge z Z hq), ← hq]
    exact hgood (by rw [hq]; simp)

/-- Deleting an edge between an inner face and the outer face: the merged face becomes the outer face. -/
theorem deleteEdge_outer {D : Diag E (Lbl K)} (hI : Inv Lbl.inv (Good' h g) D D.o) {a : E × Bool}
    {X Y : List (E × Bool)} (hX : Cyc D.φ a X) (hY : Cyc D.φ (rev a) Y)
    (hne : ¬ D.φ.SameCycle a (rev a)) (hoa : ¬ D.φ.SameCycle D.o a) (hoa' : D.φ.SameCycle D.o (rev a))
    (hla : ¬ ghost D.φ a) {z : E × Bool} {Z : List (E × Bool)} (hz : X ++ Y = z :: Z) :
    ∃ φ₁, live φ₁ + 2 ≤ live D.φ ∧ Cyc φ₁ z Z ∧ Inv Lbl.inv (Good' h g) ⟨φ₁, D.lab, z⟩ z := by
  obtain ⟨φ₁, he₁, hg₁, hmerge, hkeep⟩ := deleteEdge_spec hX hY hne hI.1
  have hdisj : ∀ w C, Cyc D.φ w C → w ∉ a :: X → w ∉ rev a :: Y →
      ∀ v ∈ w :: C, v ∉ a :: X ∧ v ∉ rev a :: Y := by
    intro w C hw h1 h2 v hv
    have hwv : D.φ.SameCycle w v := (hw.sameCycle_iff).2 hv
    refine ⟨fun h' => h1 ?_, fun h' => h2 ?_⟩
    · exact (hX.sameCycle_iff).1 (((hX.sameCycle_iff).2 h').trans hwv.symm)
    · exact (hY.sameCycle_iff).1 (((hY.sameCycle_iff).2 h').trans hwv.symm)
  have hghost : ∀ w, ghost D.φ w → ghost φ₁ w := by
    intro w hw
    have hwX : w ∉ a :: X := fun h' =>
      hla ((ghost_comp (compSetoid_of_sameCycle ((hX.sameCycle_iff).2 h'))).2 hw)
    have hwY : w ∉ rev a :: Y := fun h' => hla ((ghost_iff_rev a).2
      ((ghost_comp (compSetoid_of_sameCycle ((hY.sameCycle_iff).2 h'))).2 hw))
    exact (hkeep w [rev w] hw.cyc (hdisj w [rev w] hw.cyc hwX hwY)).ghost
  have hzz := hmerge z Z hz
  refine ⟨φ₁, live_add_two hghost hg₁ hla, hzz, he₁, hI.2.1, ?_⟩
  intro w C hw hwg hwo _
  simp only at hw hwg hwo ⊢
  have hwXY : w ∉ X ++ Y := fun h' => hwo ((hzz.sameCycle_iff).2 (by rw [← hz]; exact h'))
  have h1 : w ∉ a :: X := by
    simp only [List.mem_cons, not_or]
    exact ⟨fun e => hwg (e ▸ hg₁), fun h' => hwXY (List.mem_append_left _ h')⟩
  have h2 : w ∉ rev a :: Y := by
    simp only [List.mem_cons, not_or]
    exact ⟨fun e => hwg (e ▸ hg₁.rev_ghost), fun h' => hwXY (List.mem_append_right _ h')⟩
  obtain ⟨C₀, h0⟩ := exists_cyc D.φ w
  have hd0 := hdisj w C₀ h0 h1 h2
  have hC : C = C₀ := hw.unique (hkeep w C₀ h0 hd0)
  rw [hC]
  have hnot : ¬ D.φ.SameCycle D.o w := fun hs =>
    h2 ((hY.sameCycle_iff).1 (hoa'.symm.trans hs))
  refine hI.2.2 w C₀ h0 (fun hgw => hwg ?_) hnot hnot
  exact (hkeep w [rev w] hgw.cyc (hdisj w [rev w] hgw.cyc h1 h2)).ghost

/-- Absorbing an all-`K` trivial face into the outer face. -/
theorem move_absorb_outer {D : Diag E (Lbl K)} (hV : Valid h g D)
    (hOK : ∀ d, D.φ.SameCycle D.o d → (D.lab d).sym = none) {a : E × Bool} {X Y : List (E × Bool)}
    (hX : Cyc D.φ a X) (hY : Cyc D.φ (rev a) Y) (hne : ¬ D.φ.SameCycle a (rev a))
    (hoa : ¬ D.φ.SameCycle D.o a) (hoa' : D.φ.SameCycle D.o (rev a)) (hla : ¬ ghost D.φ a)
    (hZv : val ((a :: X).map D.lab) = 1) :
    ∃ D' : Diag E (Lbl K), Valid h g D' ∧ live D'.φ < live D.φ := by
  obtain ⟨hI, Ω, hΩ, k, hk, hval⟩ := hV
  have hK : ∀ b ∈ (D.o :: Ω).map D.lab, b.sym = none := by
    intro b hb
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hb
    exact hOK w ((hΩ.sameCycle_iff).2 hw)
  obtain ⟨Ωb, hΩb, k', hk', hvalb⟩ := rebase hΩ hval hk hK ((hΩ.sameCycle_iff).1 hoa')
  have hb := hΩb.unique hY
  rw [hb] at hvalb
  have hvXY : val ((X ++ Y).map D.lab) = ofK k' := by
    rw [← hvalb, List.map_append, val_append, List.map_cons, val_cons]
    rw [List.map_cons, val_cons] at hZv
    have hX1 : val (X.map D.lab) = (lev (D.lab a))⁻¹ := by
      rw [← one_mul (val (X.map D.lab)), ← mul_inv_cancel (lev (D.lab a))⁻¹, inv_inv, mul_assoc,
        hZv, mul_one]
    rw [hX1, hI.2.1, lev_inv]
  obtain ⟨z, Z, hz⟩ : ∃ z Z, X ++ Y = z :: Z := by
    cases hh : X ++ Y with
    | nil =>
      exfalso; rw [hh] at hvXY; simp at hvXY
      exact hk' (ofK_injective (by rw [← hvXY, map_one]))
    | cons z Z => exact ⟨z, Z, rfl⟩
  obtain ⟨φ₁, hlive, hzz, hI₁⟩ := deleteEdge_outer hI hX hY hne hoa hoa' hla hz
  exact ⟨⟨φ₁, D.lab, z⟩, ⟨hI₁, Z, hzz, k', hk', by rw [← hz]; exact hvXY⟩, by simp only; omega⟩

/-! ### Destroying a face closed under `rev` -/

theorem destroy_closed : ∀ (n : ℕ) (D : Diag E (Lbl K)) (z : E × Bool) (ZL : List (E × Bool)),
    ZL.length = n → Inv Lbl.inv (Good' h g) D z → Cyc D.φ z ZL → ¬ ghost D.φ z →
    (∀ w ∈ z :: ZL, rev w ∈ z :: ZL) → ¬ D.φ.SameCycle D.o z → OuterVal D →
    ∃ D' : Diag E (Lbl K), Valid h g D' ∧ live D'.φ < live D.φ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D z ZL hn hI hZ hzg hcl hzo hO
    obtain ⟨Ω, hΩ, k, hk, hval⟩ := hO
    have hrz : rev z ∈ ZL := by
      rcases List.mem_cons.1 (hcl z List.mem_cons_self) with h' | h'
      · exact absurd h' (rev_ne z)
      · exact h'
    obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem hrz
    obtain ⟨φ', he', hga, hkeep, -, hsame⟩ := removeEdge_spec z hI.1
    have hlive := live_remove hga hzg hkeep
    have hnd := hZ.nodup
    have hZd : ∀ w, D.φ.SameCycle z w ↔ w ∈ z :: (A₁ ++ rev z :: A₂) := fun w => hZ.sameCycle_iff
    have hoZ : ∀ w ∈ D.o :: Ω, ¬ D.φ.SameCycle z w := fun w hw hs =>
      hzo (hs.trans ((hΩ.sameCycle_iff).2 hw).symm).symm
    have hΩ' : Cyc φ' D.o Ω := hkeep D.o Ω hΩ (fun h' => hoZ z h' (Perm.SameCycle.refl _ _))
      (fun h' => hoZ _ h' ((hZd _).2 (by simp)))
    have hO' : OuterVal (⟨φ', D.lab, D.o⟩ : Diag E (Lbl K)) := ⟨Ω, hΩ', k, hk, hval⟩
    -- faces other than the closed one are unchanged
    have hother : ∀ w C, Cyc φ' w C → ¬ ghost φ' w → w ∉ A₂ ++ A₁ →
        Cyc D.φ w C ∧ ¬ ghost D.φ w ∧ ¬ D.φ.SameCycle z w := by
      intro w C hw hwg hwA
      have hwz : ¬ D.φ.SameCycle z w := by
        intro hs
        have := (hZd w).1 hs
        simp only [List.mem_cons, List.mem_append] at this hwA
        rcases this with h' | h' | h' | h'
        · exact hwg (h' ▸ hga)
        · exact hwA (Or.inr h')
        · exact hwg (h' ▸ hga.rev_ghost)
        · exact hwA (Or.inl h')
      obtain ⟨C₀, h0⟩ := exists_cyc D.φ w
      have h1 : z ∉ w :: C₀ := fun h' => hwz (((h0.sameCycle_iff).2 h').symm)
      have h2 : rev z ∉ w :: C₀ := fun h' => hwz (((hZd _).2 (by simp)).trans
        ((h0.sameCycle_iff).2 h').symm)
      have hC : C = C₀ := hw.unique (hkeep w C₀ h0 h1 h2)
      subst hC
      refine ⟨h0, fun hgw => hwg ?_, hwz⟩
      have hc := h0.unique hgw.cyc
      rw [hc] at h1 h2
      exact (hkeep w [rev w] hgw.cyc h1 h2).ghost
    cases hq : A₂ ++ A₁ with
    | nil =>
      exfalso
      rw [List.append_eq_nil_iff] at hq
      obtain ⟨rfl, rfl⟩ := hq
      exact hzg ⟨hZ.apply_head, by simpa using hZ.chain_last.2⟩
    | cons x X =>
      have hnew : Cyc φ' x X := hsame A₁ A₂ hZ x X hq
      have hI' : Inv Lbl.inv (Good' h g) (⟨φ', D.lab, D.o⟩ : Diag E (Lbl K)) x := by
        refine ⟨he', hI.2.1, fun w C hw hwg hwo hwx => ?_⟩
        simp only at hw hwg hwo hwx ⊢
        have hwA : w ∉ A₂ ++ A₁ := fun h' => hwx ((hnew.sameCycle_iff).2 (by rw [← hq]; exact h'))
        obtain ⟨h0, h1, h2⟩ := hother w C hw hwg hwA
        exact hI.2.2 w C h0 h1 (fun hs => hwo ((hΩ'.sameCycle_iff).2 ((hΩ.sameCycle_iff).1 hs))) h2
      have hnd' := List.nodup_middle.1 (List.nodup_cons.1 hnd).2
      have hzA : z ∉ A₁ ++ A₂ := by
        intro h'; apply (List.nodup_cons.1 hnd).1
        simp only [List.mem_append, List.mem_cons] at h' ⊢; tauto
      have hrzA : rev z ∉ A₁ ++ A₂ := (List.nodup_cons.1 hnd').1
      by_cases hxg : ghost φ' x
      · refine ⟨⟨φ', D.lab, D.o⟩, ⟨unexempt hI' fun C _ hg' => absurd hxg hg', hO'⟩, by simp only; omega⟩
      · have hcl' : ∀ w ∈ x :: X, rev w ∈ x :: X := by
          intro w hw
          rw [← hq] at hw ⊢
          have hwA : w ∈ A₁ ++ A₂ := by simp only [List.mem_append] at hw ⊢; tauto
          have h1 := hcl w (by simp only [List.mem_cons, List.mem_append] at hwA ⊢; tauto)
          have h2 : rev w ≠ z := fun e => hrzA (by rw [← e, rev_rev]; exact hwA)
          have h3 : rev w ≠ rev z := fun e => hzA (by
            have hwz : w = z := by rw [← rev_rev w, e, rev_rev]
            rw [← hwz]; exact hwA)
          simp only [List.mem_cons, List.mem_append] at h1 ⊢
          rcases h1 with h' | h' | h' | h'
          · exact absurd h' h2
          · exact Or.inr h'
          · exact absurd h' h3
          · exact Or.inl h'
        have hxo : ¬ φ'.SameCycle D.o x := by
          intro hs
          have hxΩ := (hΩ'.sameCycle_iff).1 hs
          apply hoZ x hxΩ
          exact (hZd x).2 (by
            have : x ∈ A₂ ++ A₁ := by rw [hq]; exact List.mem_cons_self
            simp only [List.mem_cons, List.mem_append] at this ⊢; tauto)
        have hlen : X.length < n := by
          have h1 := congrArg List.length hq
          simp at h1 hn; omega
        obtain ⟨D'', hV'', hlive''⟩ := ih X.length hlen ⟨φ', D.lab, D.o⟩ x X rfl hI' hnew hxg hcl' hxo hO'
        exact ⟨D'', hV'', by simp only at hlive''; omega⟩

end SmallCancel.FP
