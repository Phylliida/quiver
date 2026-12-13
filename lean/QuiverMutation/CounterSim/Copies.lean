import QuiverMutation.CounterSim.Outside

/-!
# Two component words (P6 proof, §4.3)

`docs/prover-prompts-2026-12-08/P6-PROOF.md`, §4.2 (last step: guard letters) and §4.3.

* `act_restrict`: guard letters do not change active rows while the guard is detached from the
  active vertices (this replaces commuting and cancelling them).
* `copy_restrict`: the two active copies have zero cross entries throughout, and the rows of copy `c`
  depend only on the letters of copy `c`.
* Connectivity of each copy of the target (complete multipartite over at least two blocks) and the
  zero cross block at the endpoint show that `π` maps copy `c` into copy `xor c d`.
* `extract_copies`: the deliverable of §§4.2–4.3.
-/

namespace CounterSim

open QuiverMutation Tang Matrix

variable {m s : ℕ}

/-- Active vertices. -/
def isA : Vtx m s → Bool
  | .inl _ => true
  | .inr _ => false

/-- The copy of an active vertex. -/
def cpy : Vtx m s → Option Bool
  | .inl ((c, _), _) => some c
  | .inr _ => none

/-- The copy of an active vertex (`false` outside). -/
def srcCopy : Vtx m s → Bool
  | .inl ((c, _), _) => c
  | .inr _ => false

/-! ### Guard letters -/

theorem act_restrict : ∀ (w : List (Vtx m s)) (B B' : Matrix (Vtx m s) (Vtx m s) ℤ),
    (∀ k ∈ w, ∀ o, k ≠ .inr (some o)) → GIsSkew B → (∀ x, B (.inr none) (.inl x) = 0) →
    (∀ x j, B (.inl x) j = B' (.inl x) j) →
    ∀ x j, gmutateSeq w B (.inl x) j = gmutateSeq (w.filter isA) B' (.inl x) j
  | [], _, _, _, _, _, hBB, x, j => hBB x j
  | k :: w, B, B', hw, hsk, hg, hBB, x, j => by
    have hw' : ∀ k' ∈ w, ∀ o, k' ≠ .inr (some o) := fun k' hk' => hw k' (List.mem_cons_of_mem _ hk')
    rcases k with y | _ | o
    · have hf : (Sum.inl y :: w : List (Vtx m s)).filter isA = .inl y :: w.filter isA := by
        simp [List.filter_cons, isA]
      rw [hf, gmutateSeq_cons, gmutateSeq_cons]
      refine act_restrict w _ _ hw' (hsk.gmutate _) (fun x => ?_) (fun x j => ?_) x j
      · by_cases hxy : x = y
        · subst hxy; rw [gmutate_apply, if_pos (Or.inr rfl), hg, neg_zero]
        · rw [gmutate_apply, if_neg (by simp [hxy]), hg x, hg y, corr_zero_left, add_zero]
      · rw [gmutate_apply, gmutate_apply, hBB x j, hBB x (.inl y), hBB y j]
    · have hf : (Sum.inr none :: w : List (Vtx m s)).filter isA = w.filter isA := by
        simp [List.filter_cons, isA]
      rw [hf, gmutateSeq_cons]
      refine act_restrict w _ _ hw' (hsk.gmutate _) (fun x => ?_) (fun x j => ?_) x j
      · rw [gmutate_apply, if_pos (Or.inl rfl), hg, neg_zero]
      · have hxg : B (.inl x) (.inr none) = 0 := by rw [hsk, hg, neg_zero]
        by_cases hj : j = .inr none
        · subst hj; rw [gmutate_apply, if_pos (Or.inr rfl), hxg, neg_zero, ← hBB x, hxg]
        · rw [gmutate_apply, if_neg (by simp [hj]), hxg, corr_zero_left, add_zero, hBB x j]
    · exact absurd rfl (hw _ (List.mem_cons_self) o)

/-! ### The two copies -/

/-- Zero entries between the two active copies. -/
def CrossZero (B : Matrix (Vtx m s) (Vtx m s) ℤ) : Prop :=
  ∀ (c : Bool) a b (γ ν : Bool), B (.inl ((c, a), γ)) (.inl ((!c, b), ν)) = 0

lemma cross_mut {B : Matrix (Vtx m s) (Vtx m s) ℤ} (hC : CrossZero B) (y : (Bool × Site m s) × Bool) :
    CrossZero (gmutate (.inl y) B) := by
  intro c a b γ ν
  obtain ⟨⟨c2, e⟩, μ⟩ := y
  rw [gmutate_apply]
  split_ifs with h
  · rw [hC, neg_zero]
  · rw [hC, zero_add]
    by_cases hc : c2 = c
    · subst hc; rw [hC, corr_zero_right]
    · have : c2 = !c := by revert hc; cases c <;> cases c2 <;> decide
      subst this
      have h0 := hC c a e γ μ
      rw [h0, corr_zero_left]

lemma cross_seq : ∀ (w : List (Vtx m s)) (B : Matrix (Vtx m s) (Vtx m s) ℤ),
    (∀ k ∈ w, isA k = true) → CrossZero B → CrossZero (gmutateSeq w B)
  | [], _, _, hC => hC
  | k :: w, B, hw, hC => by
    rw [gmutateSeq_cons]
    rcases k with y | o
    · exact cross_seq w _ (fun k hk => hw k (List.mem_cons_of_mem _ hk)) (cross_mut hC y)
    · simp [isA] at hw

theorem copy_restrict (c : Bool) (w : List (Vtx m s)) : ∀ (B B' : Matrix (Vtx m s) (Vtx m s) ℤ),
    (∀ k ∈ w, isA k = true) → CrossZero B → CrossZero B' →
    (∀ a γ j, B (.inl ((c, a), γ)) j = B' (.inl ((c, a), γ)) j) →
    ∀ a γ j, gmutateSeq w B (.inl ((c, a), γ)) j =
      gmutateSeq (w.filter (fun k => cpy k = some c)) B' (.inl ((c, a), γ)) j := by
  induction w with
  | nil => intro B B' _ _ _ hBB a γ j; exact hBB a γ j
  | cons k w ih =>
    intro B B' hw hC hC' hBB
    have hw' : ∀ k' ∈ w, isA k' = true := fun k' hk' => hw k' (List.mem_cons_of_mem _ hk')
    rcases k with ⟨⟨c2, e⟩, μ⟩ | o
    · by_cases hc : c2 = c
      · subst hc
        rw [List.filter_cons_of_pos (by simp [cpy]), gmutateSeq_cons, gmutateSeq_cons]
        refine ih _ _ hw' (cross_mut hC _) (cross_mut hC' _) (fun a γ j => ?_)
        rw [gmutate_apply, gmutate_apply, hBB a γ j, hBB a γ (.inl ((c2, e), μ)), hBB e μ j]
      · rw [List.filter_cons_of_neg (by simp [cpy, hc]), gmutateSeq_cons]
        refine ih _ _ hw' (cross_mut hC _) hC' (fun a γ j => ?_)
        have hc2 : c2 = !c := by revert hc; cases c <;> cases c2 <;> decide
        have hz : B (.inl ((c, a), γ)) (.inl ((c2, e), μ)) = 0 := by rw [hc2]; exact hC c a e γ μ
        by_cases hj : j = .inl ((c2, e), μ)
        · subst hj
          rw [gmutate_apply, if_pos (Or.inr rfl), hz, neg_zero, ← hBB a γ, hz]
        · have hne : (Sum.inl ((c, a), γ) : Vtx m s) ≠ .inl ((c2, e), μ) := by
            intro h; simp only [Sum.inl.injEq, Prod.mk.injEq] at h; exact hc h.1.1.symm
          rw [gmutate_apply, if_neg (by simp only [not_or]; exact ⟨hne, hj⟩), hz, corr_zero_left,
            add_zero, hBB a γ j]
    · simp [isA] at hw

lemma length_filter_copies (w : List (Vtx m s)) (hw : ∀ k ∈ w, isA k = true) :
    (w.filter (fun k => cpy k = some false)).length + (w.filter (fun k => cpy k = some true)).length =
      w.length := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    have ih' := ih (fun k' hk' => hw k' (List.mem_cons_of_mem _ hk'))
    rcases k with ⟨⟨c, e⟩, μ⟩ | o
    · cases c
      · rw [List.filter_cons_of_pos (by simp [cpy]), List.filter_cons_of_neg (by simp [cpy]),
          List.length_cons, List.length_cons]
        omega
      · rw [List.filter_cons_of_neg (by simp [cpy]), List.filter_cons_of_pos (by simp [cpy]),
          List.length_cons, List.length_cons]
        omega
    · simp [isA] at hw

variable (M : Machine m s)

lemma crossZero_Bst (z : Coord m s → ℤ) : CrossZero (Bst M z 0 ∅) := by
  intro c a b γ ν
  rw [Bst_aa, if_neg (by cases c <;> simp)]; ring

/-! ### The permutation respects the copies -/

lemma Bst_act_ne (z : Coord m s → ℤ) (d : Bool) {a b : Site m s} (h : blkS a ≠ blkS b) (γ ν : Bool) :
    Bst M z 0 ∅ (.inl ((d, a), γ)) (.inl ((d, b), ν)) ≠ 0 := by
  rw [Bst_aa, if_pos rfl]
  have hE := big_absE M h
  unfold absE at hE
  intro h0
  have : |sg γ * sg ν * (sg d * Esite M a b)| = |Esite M a b| := by
    simp only [abs_mul, abs_sg, one_mul]
  rw [h0, abs_zero] at this
  omega

/-- A two-colouring of a copy without bichromatic edges is constant. -/
lemma col_const (z : Coord m s → ℤ) (d : Bool) (col : Site m s → Bool → Bool)
    (hcol : ∀ a b γ ν, Bst M z 0 ∅ (.inl ((d, a), γ)) (.inl ((d, b), ν)) ≠ 0 → col a γ = col b ν)
    (a b : Site m s) (γ ν : Bool) : col a γ = col b ν := by
  by_cases h : blkS a = blkS b
  · have h1 := hcol a (other a) γ false (Bst_act_ne M z d (blk_other a).symm γ false)
    have h2 := hcol (other a) b false ν (Bst_act_ne M z d (by rw [← h]; exact blk_other a) false ν)
    rw [h1, h2]
  · exact hcol a b γ ν (Bst_act_ne M z d h γ ν)

/-- The copy structure of `π`, from the zero cross block at the endpoint. -/
lemma copy_perm {C' : Config m s} {π : Equiv.Perm (Vtx m s)} (hπ : ∀ o, π (.inr o) = .inr o)
    (hcross : ∀ (c : Bool) a b (γ ν : Bool),
      Bmat M C' (π (.inl ((c, a), γ))) (π (.inl ((!c, b), ν))) = 0) :
    ∃ d : Bool, ∀ c a γ, ∃ b ν, π (.inl ((c, a), γ)) = .inl ((xor c d, b), ν) := by
  have hact : ∀ x, ∃ y, π (.inl x) = .inl y := by
    intro x
    rcases hx : π (.inl x) with y | o
    · exact ⟨y, rfl⟩
    · exact absurd (π.injective ((hπ o).trans hx.symm)) Sum.inr_ne_inl
  have hactS : ∀ y, ∃ x, π.symm (.inl y) = .inl x := by
    intro y
    rcases hy : π.symm (.inl y) with x | o
    · exact ⟨x, rfl⟩
    · exfalso
      have := congrArg π hy
      rw [Equiv.apply_symm_apply, hπ] at this
      exact Sum.inl_ne_inr this
  have hcolc : ∀ (d' : Bool) a b (γ ν : Bool), srcCopy (π.symm (.inl ((d', a), γ))) =
      srcCopy (π.symm (.inl ((d', b), ν))) := by
    intro d'
    apply col_const M (enc (liftC C')) d' (fun b ν => srcCopy (π.symm (.inl ((d', b), ν))))
    intro a b γ ν hne
    by_contra hdiff
    obtain ⟨⟨⟨c1, a1⟩, γ1⟩, h1⟩ := hactS ((d', a), γ)
    obtain ⟨⟨⟨c2, a2⟩, γ2⟩, h2⟩ := hactS ((d', b), ν)
    rw [h1, h2] at hdiff
    simp only [srcCopy] at hdiff
    have hc2 : c2 = !c1 := by revert hdiff; cases c1 <;> cases c2 <;> decide
    have p1 : π (.inl ((c1, a1), γ1)) = .inl ((d', a), γ) := by rw [← h1, Equiv.apply_symm_apply]
    have p2 : π (.inl ((c2, a2), γ2)) = .inl ((d', b), ν) := by rw [← h2, Equiv.apply_symm_apply]
    have := hcross c1 a1 a2 γ1 γ2
    rw [← hc2, p1, p2] at this
    exact hne this
  obtain ⟨⟨⟨d, b0⟩, ν0⟩, hd⟩ := hact ((false, .inr (.inr none)), false)
  have hcold : ∀ b ν, srcCopy (π.symm (.inl ((d, b), ν))) = false := by
    intro b ν
    rw [hcolc d b b0 ν ν0, ← hd, Equiv.symm_apply_apply]; rfl
  obtain ⟨⟨⟨d1, b1⟩, ν1⟩, hd1⟩ := hact ((true, .inr (.inr none)), false)
  have hd1' : d1 = !d := by
    by_contra hne
    have e : d1 = d := by revert hne; cases d <;> cases d1 <;> decide
    have h1 := hcold b1 ν1
    rw [← e, ← hd1, Equiv.symm_apply_apply] at h1
    exact Bool.noConfusion h1
  have hcolnd : ∀ b ν, srcCopy (π.symm (.inl ((!d, b), ν))) = true := by
    intro b ν
    rw [hcolc (!d) b b1 ν ν1, ← hd1', ← hd1, Equiv.symm_apply_apply]; rfl
  refine ⟨d, fun c a γ => ?_⟩
  obtain ⟨⟨⟨d', b⟩, ν⟩, hx⟩ := hact ((c, a), γ)
  refine ⟨b, ν, ?_⟩
  rw [hx]
  have hcx : srcCopy (π.symm (.inl ((d', b), ν))) = c := by rw [← hx, Equiv.symm_apply_apply]; rfl
  have key : d' = xor c d := by
    cases hdd : decide (d' = d)
    · have : d' = !d := by revert hdd; cases d <;> cases d' <;> decide
      rw [this] at hcx
      rw [hcolnd] at hcx
      rw [this, ← hcx]; cases d <;> rfl
    · have : d' = d := of_decide_eq_true hdd
      rw [this] at hcx
      rw [hcold] at hcx
      rw [this, ← hcx]; cases d <;> rfl
  rw [key]

/-- **§4.3.** Two component words, each acting on its copy, with the copy structure of `π`. -/
theorem extract_copies {C C' : Config m s} {ks : List (Vtx m s)} {π : Equiv.Perm (Vtx m s)}
    (h : gmutateSeq ks (Bmat M C) = grelabel π (Bmat M C')) :
    ∃ (u : Bool → List (Vtx m s)) (d : Bool),
      (u false).length + (u true).length ≤ ks.length ∧
      (∀ c, ∀ k ∈ u c, ∃ a γ, k = .inl ((c, a), γ)) ∧
      (∀ c a γ j, gmutateSeq (u c) (Bmat M C) (.inl ((c, a), γ)) j =
        Bmat M C' (π (.inl ((c, a), γ))) (π j)) ∧
      (∀ c a γ, ∃ b ν, π (.inl ((c, a), γ)) = .inl ((xor c d, b), ν)) := by
  have hπ := perm_fix_out M h
  obtain ⟨ks', hno, heq, hlen⟩ := out_free M h
  have hkaA : ∀ k ∈ ks'.filter isA, isA k = true := fun k hk => (List.mem_filter.1 hk).2
  have hA := act_restrict ks' (Bmat M C) (Bmat M C) hno (Bst_skew M _ _ _)
    (outInv_init M (enc (liftC C))).g0 (fun _ _ => rfl)
  have hC : ∀ c a γ j, gmutateSeq (ks'.filter isA) (Bmat M C) (.inl ((c, a), γ)) j =
      gmutateSeq ((ks'.filter isA).filter (fun k => cpy k = some c)) (Bmat M C)
        (.inl ((c, a), γ)) j := fun c =>
    copy_restrict c _ (Bmat M C) (Bmat M C) hkaA (crossZero_Bst M _) (crossZero_Bst M _)
      (fun _ _ _ => rfl)
  have hend : ∀ x j, gmutateSeq (ks'.filter isA) (Bmat M C) (.inl x) j =
      Bmat M C' (π (.inl x)) (π j) := by
    intro x j
    rw [← hA, heq, h]; rfl
  have hcross : ∀ (c : Bool) a b (γ ν : Bool),
      Bmat M C' (π (.inl ((c, a), γ))) (π (.inl ((!c, b), ν))) = 0 := by
    intro c a b γ ν
    rw [← hend]
    exact cross_seq _ (Bmat M C) hkaA (crossZero_Bst M _) c a b γ ν
  obtain ⟨d, hd⟩ := copy_perm M hπ hcross
  refine ⟨fun c => (ks'.filter isA).filter (fun k => cpy k = some c), d, ?_, ?_, ?_, hd⟩
  · have h1 := length_filter_copies _ hkaA
    have h2 : (ks'.filter isA).length ≤ ks'.length := List.length_filter_le _ _
    beta_reduce
    omega
  · intro c k hk
    have hk' := List.mem_filter.1 hk
    have hkA := hkaA k hk'.1
    rcases k with ⟨⟨c', a⟩, γ⟩ | o
    · have : c' = c := by simpa [cpy] using hk'.2
      exact ⟨a, γ, by rw [this]⟩
    · simp [isA] at hkA
  · intro c a γ j
    rw [← hC, hend]

end CounterSim
