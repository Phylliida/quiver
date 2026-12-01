import QuiverMutation.SmallCancel.FreeProd.Blocks

/-!
# Replacing a piece of the `K`-run of a relator face (free products, part 4)

`docs/small-cancellation/DESIGN-DIAGRAMS.md`, §8. **`relGood_replace`**: in a relator reading `Q ++ S` whose prefix
`Q` consists of `K`-letters, `Q` may be replaced by any word `Q'` of `K`-letters with the same value. (Used for spur
removal, for contracting a vertex of degree 2 inside a `K`-run, and for absorbing a K-face.)
-/

namespace SmallCancel.FP

open SmallCancel SmallCancel.Diagram Monoid

set_option linter.unusedSectionVars false

variable {K : Type} [Group K] {W : ℕ} {h : Fin W → List (Fin 3)} {g : Fin W → K}

/-- The relator word with the `K`-run first. -/
def cw (hw : List (Fin 3)) (ε : Bool) (κ : List K) : List (Lbl K) :=
  κ.map Lbl.k ++ (if ε then hw else hw.reverse).map Lbl.t

theorem word_rot_cw (hw : List (Fin 3)) (ε : Bool) (κ : List K) :
    (word hw ε κ).IsRotated (cw hw ε κ) := by
  cases ε
  · simp only [word, cw, Bool.false_eq_true, if_false]; exact List.IsRotated.refl _
  · simp only [word, cw, if_true]; exact List.isRotated_append

theorem allK_eq_map {Q : List (Lbl K)} (hQ : ∀ a ∈ Q, a.sym = none) :
    ∃ vs : List K, Q = vs.map Lbl.k ∧ kval Q = vs.prod := by
  induction Q with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons a Q ih =>
    obtain ⟨vs, rfl, hv⟩ := ih fun b hb => hQ b (List.mem_cons_of_mem _ hb)
    cases a with
    | t i => exact absurd (hQ _ List.mem_cons_self) (by simp)
    | k y => exact ⟨y :: vs, rfl, by simp [kval, hv]⟩

theorem kval_map_k (vs : List K) : kval (vs.map Lbl.k) = vs.prod := by
  induction vs with
  | nil => rfl
  | cons y vs ih => simp [kval, ih]

/-- **Segment replacement** inside the `K`-run. -/
theorem relGood_replace (hn : ∀ j, 0 < (h j).length) {Q Q' S : List (Lbl K)}
    (hg : RelGood h g (Q ++ S)) (hQ : Q ≠ []) (hQK : ∀ a ∈ Q, a.sym = none)
    (hQ'K : ∀ a ∈ Q', a.sym = none) (hv : kval Q' = kval Q) : RelGood h g (Q' ++ S) := by
  obtain ⟨j, ε, κ, hκ, hr⟩ := hg
  obtain ⟨T, hT⟩ : ∃ T : List (Lbl K), T = (if ε then h j else (h j).reverse).map Lbl.t := ⟨_, rfl⟩
  have hcw : ∀ κ₀ : List K, cw (h j) ε κ₀ = κ₀.map Lbl.k ++ T := fun κ₀ => by rw [hT]; rfl
  have hTne : T ≠ [] := by
    apply List.ne_nil_of_length_pos
    rw [hT, List.length_map]; split_ifs <;> simp [hn j]
  have hTt : ∀ a ∈ T, a.sym ≠ none := by
    intro a ha; simp only [hT, List.mem_map] at ha; obtain ⟨i, -, rfl⟩ := ha; simp
  obtain ⟨r, hr'⟩ := (hr.trans (word_rot_cw (h j) ε κ)).symm
  rw [← List.rotate_mod] at hr'
  set r' := r % (cw (h j) ε κ).length
  have hlen : (cw (h j) ε κ).length = κ.length + T.length := by rw [hcw]; simp
  have hr'lt : r' < κ.length + T.length := by
    rw [← hlen]; apply Nat.mod_lt; rw [hlen]; have := List.length_pos_of_ne_nil hTne; omega
  -- the rotation does not start inside the `t`-block
  have hrk : r' ≤ κ.length := by
    by_contra hc
    have h1 : (cw (h j) ε κ).rotate r' = T.drop (r' - κ.length) ++ (κ.map Lbl.k ++ T.take (r' - κ.length)) := by
      rw [hcw, rot_app_right _ _ (by rw [List.length_map]; omega) (by rw [List.length_map]; omega)]
      simp [List.append_assoc]
    rw [h1] at hr'
    obtain ⟨a, Q₀, rfl⟩ : ∃ a Q₀, Q = a :: Q₀ := by
      cases Q with
      | nil => exact absurd rfl hQ
      | cons a Q₀ => exact ⟨a, Q₀, rfl⟩
    have hd : (T.drop (r' - κ.length)) ≠ [] := by
      simp [List.drop_eq_nil_iff]; omega
    obtain ⟨b, T', hb⟩ : ∃ b T', T.drop (r' - κ.length) = b :: T' := by
      cases hh : T.drop (r' - κ.length) with
      | nil => exact absurd hh hd
      | cons b T' => exact ⟨b, T', rfl⟩
    rw [hb] at hr'
    simp only [List.cons_append, List.cons.injEq] at hr'
    have hbT : b ∈ T := List.mem_of_mem_drop (hb ▸ List.mem_cons_self)
    exact hTt b hbT (hr'.1 ▸ hQK a List.mem_cons_self)
  have h2 : (cw (h j) ε κ).rotate r' = (κ.drop r').map Lbl.k ++ T ++ (κ.take r').map Lbl.k := by
    rw [hcw, rot_app_left _ _ (by simpa using hrk), List.map_drop, List.map_take]
  rw [h2] at hr'
  -- `Q` lies inside the remaining part of the `K`-run
  have hQle : Q.length ≤ (κ.drop r').length := by
    by_contra hc
    push_neg at hc
    obtain ⟨b, T', hb⟩ : ∃ b T', T = b :: T' := by
      cases hh : T with
      | nil => exact absurd hh hTne
      | cons b T' => exact ⟨b, T', rfl⟩
    have hL : (Q ++ S)[(κ.drop r').length]? = Q[(κ.drop r').length]? :=
      List.getElem?_append_left hc
    have hR : ((κ.drop r').map Lbl.k ++ T ++ (κ.take r').map Lbl.k)[(κ.drop r').length]? = some b := by
      rw [List.append_assoc, List.getElem?_append_right (by simp), hb]
      simp
    rw [← hr', hR] at hL
    have hmem : b ∈ Q := List.mem_of_getElem? hL.symm
    exact hTt b (hb ▸ List.mem_cons_self) (hQK b hmem)
  have hQle' : Q.length ≤ κ.length - r' := by simpa using hQle
  have hsplit := hr'.symm
  rw [List.append_assoc, ← List.take_append_drop Q.length ((κ.drop r').map Lbl.k), List.append_assoc]
    at hsplit
  have hQ1 : Q = ((κ.drop r').map Lbl.k).take Q.length := by
    have := (List.append_inj hsplit (by simp; omega)).1
    first | exact this | exact this.symm
  have hS1 : S = ((κ.drop r').map Lbl.k).drop Q.length ++ (T ++ (κ.take r').map Lbl.k) := by
    have := (List.append_inj hsplit (by simp; omega)).2
    first | exact this | exact this.symm
  obtain ⟨vs, rfl, hvs⟩ := allK_eq_map hQ'K
  set κ' := κ.take r' ++ vs ++ (κ.drop r').drop Q.length
  refine ⟨j, ε, κ', ?_, ?_⟩
  · have hQv : kval Q = ((κ.drop r').take Q.length).prod := by
      conv_lhs => rw [hQ1]
      rw [← List.map_take, kval_map_k]
    have e1 : κ.prod = (κ.take r').prod * (((κ.drop r').take Q.length).prod *
        ((κ.drop r').drop Q.length).prod) := by
      rw [← List.prod_append, List.take_append_drop, ← List.prod_append, List.take_append_drop]
    rw [← hκ, e1]
    simp only [κ', List.prod_append]
    rw [← hvs, hv, hQv, mul_assoc]
  · refine List.IsRotated.trans ?_ (word_rot_cw (h j) ε κ').symm
    have hk' : r' ≤ κ'.length := by simp [κ']; omega
    have htk : (κ.take r').length = r' := by simp; omega
    have hdrop : (κ'.map Lbl.k).drop r' = vs.map Lbl.k ++ ((κ.drop r').drop Q.length).map Lbl.k := by
      simp only [κ', List.map_append, List.append_assoc]
      rw [List.drop_left' (by simp only [List.length_map, htk])]
    have htake : (κ'.map Lbl.k).take r' = (κ.take r').map Lbl.k := by
      simp only [κ', List.map_append, List.append_assoc]
      rw [List.take_left' (by simp only [List.length_map, htk])]
    refine List.IsRotated.symm ⟨r', ?_⟩
    rw [hcw, rot_app_left _ _ (by simpa using hk'), hdrop, htake, hS1, ← List.map_drop]
    simp [List.append_assoc]

end SmallCancel.FP
