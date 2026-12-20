import QuiverMutation.TLP.Acyc

/-!
# Stars: exponentially many TLP classes; NT Cor 1.31 is false — milestone TLP2/M3

[NT] S. Neville, H. Thomas, *A skew-symmetrizable extension of the theory of cyclically ordered
quivers* (manuscript, December 2026; `spth.tex`), Corollary after Prop "totally linearly proper is
hereditary" (Cor 1.31): "Up to wiggles, there are at most `n` totally linearly proper orderings for
`B`, represented by tearing the cyclic ordering found in Theorem 1.29."
[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, last paragraph of "Acyclic quivers, stars and
the count (L1)"; `P10-RESULTS.md` item 2.

* `star k a b`: the star with `k` incoming leaves `0, …, k-1` (arrows `l → k` of multiplicity
  `a l > 0`), centre `k` and one outgoing leaf `k + 1` (arrow `k → k + 1` of multiplicity `b > 0`).
* `cutPat B o`: the cut degrees of `o` on the arrows (zero elsewhere); two orders are linearly
  wiggle equivalent iff they have the same pattern (`cutPat_eq_iff`), so patterns of TLP orders are
  the TLP linear wiggle classes.
* **`star_tlp_card`**: the star has exactly `2^k + 1` TLP linear wiggle classes (any set of incoming
  leaves cut, outgoing arrow uncut; or only the outgoing arrow cut), by `tlp_acyclic_iff`.
* **`nt_cor_1_31_false`**: for `k = 2` and all weights `2` (`n = 4`), there are `5 > 4` TLP classes,
  and for every cyclic ordering `σ` some TLP order is not linearly wiggle equivalent to any tearing
  `rot^[m] σ` of `σ`.
-/

namespace QuiverMutation.TLP

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-! ### Cut patterns = linear wiggle classes -/

/-- The cut degrees of `o` on the arrows of `B` (`0` off the arrows). -/
def cutPat (B : Mat n) (o : Equiv.Perm (Fin n)) (i j : Fin n) : ℤ :=
  if 0 < B i j then cutDeg o i j else 0

/-- Two orders have the same cut pattern iff they are linearly wiggle equivalent. -/
theorem cutPat_eq_iff {B : Mat n} (hB : IsSkew B) {o o' : Equiv.Perm (Fin n)} :
    cutPat B o = cutPat B o' ↔ LWEquiv B o o' := by
  rw [lwEquiv_iff_cutDeg hB]
  constructor
  · intro h i j hij
    have := congrFun (congrFun h i) j
    simpa [cutPat, hij] using this
  · intro h
    funext i j
    unfold cutPat
    split_ifs with hij
    · exact h i j hij
    · rfl

/-- A `{0,1}`-height that does not decrease along arrows is realized by an order (vertices of height
`1` first, then those of height `0`, each in a topological order `o₀`). -/
theorem exists_order_of_height {B : Mat n} {o₀ : Equiv.Perm (Fin n)}
    (htop : ∀ v w, 0 < B v w → opos o₀ v < opos o₀ w) {h : Fin n → ℤ}
    (h01 : ∀ i, h i = 0 ∨ h i = 1) (hmono : ∀ i j, 0 < B i j → h i ≤ h j) :
    ∃ o, IsTear B o h := by
  set f : Fin n → ℕ := fun v => (1 - h v).toNat * n + opos o₀ v with hf
  have f0 : ∀ v, h v = 0 → f v = n + opos o₀ v := fun v e => by simp [hf, e]
  have f1 : ∀ v, h v = 1 → f v = opos o₀ v := fun v e => by simp [hf, e]
  have hinj : Function.Injective f := by
    intro v w e
    have := f0 v; have := f1 v; have := f0 w; have := f1 w
    have := h01 v; have := h01 w
    have hv := opos_lt o₀ v
    have hw := opos_lt o₀ w
    exact opos_injective o₀ (by omega)
  refine ⟨ofKey f hinj, h01, fun i j hij => ?_⟩
  have h1 := htop i j hij
  have h2 := hmono i j hij
  have hi := opos_lt o₀ i
  have hj := opos_lt o₀ j
  have := f0 i; have := f1 i; have := f0 j; have := f1 j
  have := h01 i; have := h01 j
  unfold cutDeg
  simp only [opos_ofKey_lt_iff]
  split_ifs <;> omega

/-! ### The star -/

/-- The star with `k` incoming leaves `0, …, k-1` (arrow `l → k` of multiplicity `a l`), centre `k`,
and one outgoing leaf `k + 1` (arrow `k → k + 1` of multiplicity `b`). -/
def star (k : ℕ) (a : ℕ → ℤ) (b : ℤ) : Mat (k + 2) := fun i j =>
  if i.val < k ∧ j.val = k then a i.val
  else if i.val = k ∧ j.val < k then -a j.val
  else if i.val = k ∧ j.val = k + 1 then b
  else if i.val = k + 1 ∧ j.val = k then -b
  else 0

variable {k : ℕ} {a : ℕ → ℤ} {b : ℤ}

lemma star_isSkew (k : ℕ) (a : ℕ → ℤ) (b : ℤ) : IsSkew (star k a b) := by
  intro i j
  unfold star
  split_ifs <;> first | ring1 | omega

lemma star_pos_iff (ha : ∀ l < k, 0 < a l) (hb : 0 < b) (i j : Fin (k + 2)) :
    0 < star k a b i j ↔ (i.val < k ∧ j.val = k) ∨ (i.val = k ∧ j.val = k + 1) := by
  have hai := ha i.val
  have haj := ha j.val
  unfold star
  split_ifs <;> constructor <;> intro <;> omega

lemma star_upperLabelled (ha : ∀ l < k, 0 < a l) (hb : 0 < b) : UpperLabelled (star k a b) := by
  intro i j hij
  rw [Fin.lt_def] at hij
  have hai := ha i.val
  unfold star
  split_ifs <;> omega

lemma star_isAcyclic (ha : ∀ l < k, 0 < a l) (hb : 0 < b) : IsAcyclic (star k a b) :=
  ⟨1, by rw [relabel_one]; exact star_upperLabelled ha hb⟩

/-- The pattern with the incoming arrows from the leaves in `S` cut. -/
def patS (k : ℕ) (S : Finset ℕ) (i j : Fin (k + 2)) : ℤ :=
  if i.val ∈ S ∧ j.val = k then 1 else 0

/-- The pattern with only the outgoing arrow cut. -/
def pat1 (k : ℕ) (i j : Fin (k + 2)) : ℤ :=
  if i.val = k ∧ j.val = k + 1 then 1 else 0

/-- The `2^k + 1` TLP patterns of the star. -/
def starPats (k : ℕ) : Finset (Fin (k + 2) → Fin (k + 2) → ℤ) :=
  (Finset.range k).powerset.image (patS k) ∪ {pat1 k}

lemma card_starPats (k : ℕ) : (starPats k).card = 2 ^ k + 1 := by
  unfold starPats
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injOn, Finset.card_powerset,
    Finset.card_range, Finset.card_singleton]
  · intro S hS S' hS' e
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
      at hS hS'
    ext l
    by_cases hl : l < k
    · have := congrFun (congrFun e ⟨l, by omega⟩) ⟨k, by omega⟩
      simp only [patS, and_true] at this
      by_cases h1 : l ∈ S <;> by_cases h2 : l ∈ S' <;> simp_all
    · constructor <;> intro h
      · exact absurd (Finset.mem_range.1 (hS h)) hl
      · exact absurd (Finset.mem_range.1 (hS' h)) hl
  · rw [Finset.disjoint_singleton_right]
    intro hmem
    obtain ⟨S, hS, e⟩ := Finset.mem_image.1 hmem
    have := congrFun (congrFun e ⟨k, by omega⟩) ⟨k + 1, by omega⟩
    have hkS : k ∉ S := fun h => by
      have := Finset.mem_range.1 (Finset.mem_powerset.1 hS h); omega
    simp [patS, pat1, hkS] at this

/-- The cut patterns of the TLP orders of the star are exactly `starPats k`. -/
theorem star_tlp_pats (ha : ∀ l < k, 0 < a l) (hb : 0 < b) :
    cutPat (star k a b) '' {o | TLP (star k a b) o} = ↑(starPats k) := by
  have hB := star_isSkew k a b
  have hA := star_isAcyclic ha hb
  have hpos := star_pos_iff ha hb
  set c : Fin (k + 2) := ⟨k, by omega⟩
  set r : Fin (k + 2) := ⟨k + 1, by omega⟩
  ext P
  simp only [Set.mem_image, Set.mem_setOf_eq, Finset.coe_union, Finset.coe_image,
    Finset.coe_singleton, starPats, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨o, hT, rfl⟩
    obtain ⟨h, h01, hd⟩ := (tlp_acyclic_iff hB hA o).1 hT
    have hcr := hd c r ((hpos c r).2 (Or.inr ⟨rfl, rfl⟩))
    have hlc : ∀ i : Fin (k + 2), i.val < k → cutDeg o i c = h c - h i := fun i hi =>
      hd i c ((hpos i c).2 (Or.inl ⟨hi, rfl⟩))
    rcases h01 c with hc | hc
    · -- centre at height `0`: no incoming arrow is cut
      have hl0 : ∀ i : Fin (k + 2), i.val < k → cutDeg o i c = 0 := fun i hi => by
        have := hlc i hi
        rcases cutDeg_mem o i c with e | e <;> rcases h01 i with f | f <;> omega
      rcases h01 r with hr | hr
      · left
        refine ⟨∅, by simp, ?_⟩
        funext i j
        simp only [patS, cutPat, Finset.notMem_empty, false_and, if_false]
        split_ifs with hij
        · rcases (hpos i j).1 hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
          · have : j = c := Fin.ext hj
            subst this; exact (hl0 i hi).symm
          · have e1 : i = c := Fin.ext hi
            have e2 : j = r := Fin.ext hj
            subst e1 e2; rw [hcr, hr, hc]; norm_num
        · rfl
      · right
        funext i j
        simp only [pat1, cutPat]
        split_ifs with hij h2 h2
        · have e1 : i = c := Fin.ext h2.1
          have e2 : j = r := Fin.ext h2.2
          subst e1 e2; rw [hcr, hr, hc]; norm_num
        · rcases (hpos i j).1 hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
          · have : j = c := Fin.ext hj
            subst this; exact hl0 i hi
          · exact absurd ⟨hi, hj⟩ h2
        · exact absurd ((hpos i j).2 (Or.inr h2)) hij
        · rfl
    · -- centre at height `1`: the outgoing arrow is uncut
      have hr1 : h r = 1 := by
        rcases h01 r with e | e
        · rw [e, hc] at hcr; rcases cutDeg_mem o c r with f | f <;> omega
        · exact e
      left
      refine ⟨(Finset.range k).filter fun l => ∃ i : Fin (k + 2), i.val = l ∧ h i = 0,
        Finset.mem_powerset.2 (Finset.filter_subset _ _), ?_⟩
      funext i j
      symm
      simp only [patS, cutPat, Finset.mem_filter, Finset.mem_range]
      have hmem : ∀ i : Fin (k + 2), (∃ i' : Fin (k + 2), i'.val = i.val ∧ h i' = 0) ↔ h i = 0 :=
        fun i => ⟨fun ⟨i', e, h'⟩ => by rwa [← Fin.ext e], fun h' => ⟨i, rfl, h'⟩⟩
      simp only [hmem]
      split_ifs with hij h2 h2
      · rcases (hpos i j).1 hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
        · have : j = c := Fin.ext hj
          subst this; rw [hlc i hi, hc, h2.1.2]; norm_num
        · omega
      · rcases (hpos i j).1 hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
        · have : j = c := Fin.ext hj
          subst this
          rw [hlc i hi, hc]
          rcases h01 i with e | e
          · exact absurd ⟨⟨hi, e⟩, hj⟩ h2
          · rw [e]; norm_num
        · have e1 : i = c := Fin.ext hi
          have e2 : j = r := Fin.ext hj
          subst e1 e2; rw [hcr, hr1, hc]; norm_num
      · exact absurd ((hpos i j).2 (Or.inl ⟨h2.1.1, h2.2⟩)) hij
      · rfl
  · have htop : ∀ v w, 0 < star k a b v w → opos 1 v < opos 1 w := by
      intro v w hvw
      simp only [opos, Equiv.Perm.one_symm, Equiv.Perm.one_apply]
      rcases (hpos v w).1 hvw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    rintro (⟨S, hS, rfl⟩ | rfl)
    · -- leaves of `S` at height `0`, everything else at height `1`
      have hSk : ∀ l ∈ S, l < k := fun l hl => Finset.mem_range.1 (Finset.mem_powerset.1 hS hl)
      set h : Fin (k + 2) → ℤ := fun i => if i.val ∈ S then 0 else 1 with hh
      obtain ⟨o, ht⟩ := exists_order_of_height htop (h := h) (fun i => by simp only [hh]; split_ifs <;> simp)
        (fun i j hij => by
          rcases (hpos i j).1 hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
          · have : j.val ∉ S := fun hm => by have := hSk _ hm; omega
            simp only [hh, if_neg this]; split_ifs <;> norm_num
          · have h1 : i.val ∉ S := fun hm => by have := hSk _ hm; omega
            have h2 : j.val ∉ S := fun hm => by have := hSk _ hm; omega
            simp only [hh, if_neg h1, if_neg h2, le_refl])
      refine ⟨o, (tlpOnline_of_tear hB ht).tlp, ?_⟩
      funext i j
      simp only [patS, cutPat]
      split_ifs with hij h2 h2
      · rw [ht.2 i j hij, hh]
        have hjS : j.val ∉ S := fun hm => by have := hSk _ hm; omega
        simp only [if_neg hjS, if_pos h2.1]; norm_num
      · rw [ht.2 i j hij, hh]
        rcases (hpos i j).1 hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
        · have hiS : i.val ∉ S := fun hm => h2 ⟨hm, hj⟩
          have hjS : j.val ∉ S := fun hm => by have := hSk _ hm; omega
          simp only [if_neg hiS, if_neg hjS]; norm_num
        · have h1 : i.val ∉ S := fun hm => by have := hSk _ hm; omega
          have h3 : j.val ∉ S := fun hm => by have := hSk _ hm; omega
          simp only [if_neg h1, if_neg h3]; norm_num
      · exact absurd ((hpos i j).2 (Or.inl ⟨hSk _ h2.1, h2.2⟩)) hij
      · rfl
    · -- only the outgoing leaf at height `1`
      set h : Fin (k + 2) → ℤ := fun i => if i.val = k + 1 then 1 else 0 with hh
      obtain ⟨o, ht⟩ := exists_order_of_height htop (h := h) (fun i => by simp only [hh]; split_ifs <;> simp)
        (fun i j hij => by
          simp only [hh]
          rcases (hpos i j).1 hij with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;> split_ifs <;> omega)
      refine ⟨o, (tlpOnline_of_tear hB ht).tlp, ?_⟩
      funext i j
      simp only [pat1, cutPat]
      split_ifs with hij h2 h2
      · rw [ht.2 i j hij, hh]; simp only [if_pos h2.2, if_neg (show i.val ≠ k + 1 by omega)]
        norm_num
      · rw [ht.2 i j hij, hh]
        rcases (hpos i j).1 hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
        · simp only [if_neg (show i.val ≠ k + 1 by omega), if_neg (show j.val ≠ k + 1 by omega)]
          norm_num
        · exact absurd ⟨hi, hj⟩ h2
      · exact absurd ((hpos i j).2 (Or.inr h2)) hij
      · rfl

/-- **[P10, L1 count]** The star with `k` incoming leaves and one outgoing leaf (any positive
multiplicities) has exactly `2^k + 1` linear wiggle classes of TLP orders (`cutPat_eq_iff`: cut
patterns are the linear wiggle classes). -/
theorem star_tlp_card (ha : ∀ l < k, 0 < a l) (hb : 0 < b) :
    (cutPat (star k a b) '' {o | TLP (star k a b) o}).ncard = 2 ^ k + 1 := by
  rw [star_tlp_pats ha hb, Set.ncard_coe_finset, card_starPats]

/-! ### Tearings of a cyclic ordering, and [NT, Cor 1.31] -/

lemma rot_iterate_apply (o : Equiv.Perm (Fin n)) (p : ℕ) (a : Fin n) :
    (rot^[p] o) a = o ((finRotate n)^[p] a) := by
  induction p generalizing o with
  | zero => rfl
  | succ p ih =>
    rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply']
    rfl

lemma val_finRotate_succ (m : ℕ) (x : Fin (m + 1)) :
    (finRotate (m + 1) x).val = (x.val + 1) % (m + 1) := by
  have hx := x.isLt
  rw [coe_finRotate]
  split_ifs with h
  · subst h; simp
  · have : x.val ≠ m := fun e => h (Fin.ext e)
    rw [Nat.mod_eq_of_lt (by omega)]

lemma val_finRotate_iterate (m p : ℕ) (a : Fin (m + 1)) :
    ((finRotate (m + 1))^[p] a).val = (a.val + p) % (m + 1) := by
  induction p with
  | zero => simp [Nat.mod_eq_of_lt a.isLt]
  | succ p ih =>
    rw [Function.iterate_succ_apply', val_finRotate_succ, ih, Nat.mod_add_mod, add_assoc]

/-- A cyclic ordering has only `n` tearings: `rot^[n] o = o`. -/
lemma rot_iterate_period (m : ℕ) (o : Equiv.Perm (Fin (m + 1))) : rot^[m + 1] o = o := by
  ext a
  rw [rot_iterate_apply]
  congr 2
  apply Fin.ext
  rw [val_finRotate_iterate, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

lemma rot_iterate_mod (m : ℕ) (o : Equiv.Perm (Fin (m + 1))) (p : ℕ) :
    rot^[p] o = rot^[p % (m + 1)] o := by
  conv_lhs => rw [← Nat.mod_add_div p (m + 1)]
  rw [Function.iterate_add_apply, Function.iterate_mul,
    Function.iterate_fixed (rot_iterate_period m o)]

/-- **[NT, Cor 1.31]** as stated: for every matrix `B` there is a cyclic ordering `σ` such that every
totally linearly proper ordering of `B` is, up to linear wiggles, one of the `n` tearings
`rot^[m] σ` of `σ` (in particular there are at most `n` TLP orderings up to wiggles). -/
def NTCor131 : Prop :=
  ∀ (n : ℕ) (B : Mat n), IsSkew B →
    ∃ σ : Equiv.Perm (Fin n), ∀ o, TLP B o → ∃ m : ℕ, LWEquiv B o (rot^[m] σ)

/-- The star of [P10, Theorem L1]: arrows `l₁ → c`, `l₂ → c`, `c → l₃`, each of multiplicity `2`
(acyclic, wild). -/
def starNT : Mat 4 := star 2 (fun _ => 2) 2

/-- **[NT, Cor 1.31] is false** [P10, L1]: the star `starNT` (`n = 4`) is skew-symmetric and acyclic,
has `5 > 4` linear wiggle classes of TLP orders, and for every cyclic ordering `σ` some TLP order is
not linearly wiggle equivalent to any tearing of `σ`. -/
theorem nt_cor_1_31_false :
    IsSkew starNT ∧ IsAcyclic starNT ∧ (cutPat starNT '' {o | TLP starNT o}).ncard = 5 ∧
      ∀ σ : Equiv.Perm (Fin 4), ∃ o, TLP starNT o ∧ ∀ m : ℕ, ¬ LWEquiv starNT o (rot^[m] σ) := by
  have ha : ∀ l < 2, (0 : ℤ) < (fun _ => (2 : ℤ)) l := fun _ _ => by norm_num
  have hb : (0 : ℤ) < 2 := by norm_num
  have hB : IsSkew starNT := star_isSkew _ _ _
  have hcard : (cutPat starNT '' {o | TLP starNT o}).ncard = 5 := star_tlp_card ha hb
  refine ⟨hB, star_isAcyclic ha hb, hcard, fun σ => ?_⟩
  by_contra hcon
  push Not at hcon
  have hsub : cutPat starNT '' {o | TLP starNT o} ⊆
      ↑((Finset.range 4).image fun m => cutPat starNT (rot^[m] σ)) := by
    rintro P ⟨o, hT, rfl⟩
    obtain ⟨m, hm⟩ := hcon o hT
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    refine ⟨m % 4, Nat.mod_lt _ (by norm_num), ?_⟩
    rw [← rot_iterate_mod 3 σ m]
    exact ((cutPat_eq_iff hB).2 hm).symm
  have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, hcard] at h1
  have h2 := Finset.card_image_le (s := Finset.range 4) (f := fun m => cutPat starNT (rot^[m] σ))
  rw [Finset.card_range] at h2
  omega

/-- **[NT, Cor 1.31] is false.** -/
theorem not_ntCor131 : ¬ NTCor131 := by
  intro h
  obtain ⟨σ, hσ⟩ := h 4 starNT nt_cor_1_31_false.1
  obtain ⟨o, hT, hno⟩ := nt_cor_1_31_false.2.2.2 σ
  obtain ⟨m, hm⟩ := hσ o hT
  exact hno m hm

end QuiverMutation.TLP
