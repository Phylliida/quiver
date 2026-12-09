import QuiverMutation.Restoring.TorsionWords
import QuiverMutation.Restoring.FreeMain
import QuiverMutation.Restoring.CorankTwo
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Restoring groups of strict sources are torsion-free

A purported finite-order loop is minimized first by its length and then by the length of the path
from the strict source to its base. Strict normalization of the conjugated power exhibits a
cancellable pair. The location of the pair either shortens one of the two words or forces a zero row.
-/

namespace Restoring

open QuiverMutation Matrix Tang KDesc

namespace Torsion

variable {n : ℕ} {B : Mat n}

lemma step_matrix (hB : IsSkew B) {w u : List (Fin n)} (h : Step B w u) :
    mutateSeq w B = mutateSeq u B := by
  cases h with
  | cancel pre post i => simp [mutateSeq_append]
  | comm pre post i j hzero =>
      rw [← mutateSeq_eq_gmutateSeq] at hzero
      by_cases hij : i = j
      · subst j
        rfl
      · have hsk := mutateSeq_isSkew pre hB
        have hzero' : mutateSeq pre B j i = 0 := by rw [hsk i j, hzero, neg_zero]
        have hc : mutate j (mutate i (mutateSeq pre B)) = mutate i (mutate j (mutateSeq pre B)) := by
          simpa [mutate_eq_gmutate] using gmutate_comm hij hzero hzero'
        simp [mutateSeq_append, hc]

lemma step_extensions (hB : IsSkew B) {w u : List (Fin n)} (h : Step B w u)
    {m : ℕ} (E : XMat n m) (hE : actBlock E = B) : actW w E = actW u E := by
  cases h with
  | cancel pre post i =>
      rw [actW_append, actW_append]
      change actW post (gmutate (Sum.inl i) (gmutate (Sum.inl i) (actW pre E))) = _
      rw [gmutate_gmutate]
  | comm pre post i j hzero =>
      rw [← mutateSeq_eq_gmutateSeq] at hzero
      by_cases hij : i = j
      · subst j
        rfl
      · have hsk := mutateSeq_isSkew pre hB
        have hzero' : mutateSeq pre B j i = 0 := by rw [hsk i j, hzero, neg_zero]
        have hblock : actBlock (actW pre E) = mutateSeq pre B := by rw [actBlock_gmutateSeq, hE]
        have hab : actW pre E (Sum.inl i) (Sum.inl j) = 0 := by
          change actBlock (actW pre E) i j = 0
          rwa [hblock]
        have hba : actW pre E (Sum.inl j) (Sum.inl i) = 0 := by
          change actBlock (actW pre E) j i = 0
          rwa [hblock]
        have hne : (Sum.inl i : Fin n ⊕ Fin m) ≠ Sum.inl j := fun he => hij (Sum.inl.inj he)
        have hc := gmutate_comm (B := actW pre E) hne hab hba
        rw [actW_append, actW_append]
        change actW post (gmutate (Sum.inl j) (gmutate (Sum.inl i) (actW pre E))) =
          actW post (gmutate (Sum.inl i) (gmutate (Sum.inl j) (actW pre E)))
        rw [hc]

lemma reduces_matrix (hB : IsSkew B) {w u : List (Fin n)} (h : Reduces B w u) :
    mutateSeq w B = mutateSeq u B := by
  induction h with
  | refl => rfl
  | tail _ he ih => exact ih.trans (step_matrix hB he)

lemma reduces_extensions (hB : IsSkew B) {w u : List (Fin n)} (h : Reduces B w u)
    {m : ℕ} (E : XMat n m) (hE : actBlock E = B) : actW w E = actW u E := by
  induction h with
  | refl => rfl
  | tail _ he ih => exact ih.trans (step_extensions hB he E hE)

/-- A nonidentity restoring action whose `m`-th power is the identity. -/
def FiniteLoop (B : Mat n) (m : ℕ) (w : List (Fin n)) : Prop :=
  ∃ hw : Restores B w, actPerm hw ≠ 1 ∧ actPerm hw ^ m = 1

lemma FiniteLoop.ne_nil {m : ℕ} {w : List (Fin n)} (h : FiniteLoop B m w) : w ≠ [] := by
  rintro rfl
  obtain ⟨_, hn, _⟩ := h
  exact hn (actPerm_nil B)

lemma FiniteLoop.reduce (hB : IsSkew B) {m : ℕ} {w u : List (Fin n)} (h : FiniteLoop B m w)
    (hr : Reduces B w u) : FiniteLoop B m u := by
  obtain ⟨hw, hn, hp⟩ := h
  have hu : Restores B u := (reduces_matrix hB hr).symm.trans hw
  have he : actPerm hw = actPerm hu := by
    apply Equiv.Perm.ext
    rintro ⟨r, E, hE⟩
    exact ext_eq (reduces_extensions hB hr E hE.2)
  exact ⟨hu, he ▸ hn, he ▸ hp⟩

lemma conjugate_restores {C : Mat n} {d w : List (Fin n)} (hd : mutateSeq d B = C)
    (hw : Restores C w) : Restores B (d ++ w ++ d.reverse) := by
  unfold Restores at hw ⊢
  simp only [mutateSeq_append, hd, hw]
  rw [← hd, mutateSeq_reverse]

lemma actPerm_conjugate {C : Mat n} {d w : List (Fin n)} (hd : mutateSeq d B = C) (hw : Restores C w) :
    actPerm (conjugate_restores hd hw) = (extEquiv d hd).symm.permCongrHom (actPerm hw) := by
  apply Equiv.Perm.ext
  rintro ⟨r, E, hE⟩
  apply ext_eq
  change actW (d ++ w ++ d.reverse) E = actW d.reverse (actW w (actW d E))
  simp only [actW_append]

lemma FiniteLoop.conjugate {C : Mat n} {m : ℕ} {d w : List (Fin n)} (hd : mutateSeq d B = C)
    (h : FiniteLoop C m w) : FiniteLoop B m (d ++ w ++ d.reverse) := by
  obtain ⟨hw, hn, hp⟩ := h
  let F := (extEquiv d hd).symm.permCongrHom
  have he : actPerm (conjugate_restores hd hw) = F (actPerm hw) := actPerm_conjugate hd hw
  refine ⟨conjugate_restores hd hw, ?_, ?_⟩
  · rw [he, ← map_one F]
    exact F.injective.ne hn
  · rw [he, ← map_pow, hp, map_one]

lemma FiniteLoop.conjugate_one {m : ℕ} {w : List (Fin n)} (h : FiniteLoop B m w) (i : Fin n) :
    FiniteLoop (mutate i B) m ([i] ++ w ++ [i]) := by
  exact FiniteLoop.conjugate (by simp : mutateSeq [i] (mutate i B) = B) h

lemma restores_repeat {w : List (Fin n)} (hw : Restores B w) (m : ℕ) :
    Restores B ((List.replicate m w).flatten) := by
  induction m with
  | zero => exact Restores.nil B
  | succ m ih => simpa [List.replicate_succ] using hw.append ih

lemma actPerm_repeat {w : List (Fin n)} (hw : Restores B w) (m : ℕ) :
    actPerm (restores_repeat hw m) = actPerm hw ^ m := by
  induction m with
  | zero => exact actPerm_nil B
  | succ m ih =>
      rw [pow_succ, ← ih, ← actPerm_append hw (restores_repeat hw m)]
      congr 1

lemma labels_repeat {w : List (Fin n)} (hw : Restores B w) (m : ℕ) :
    labels B ((List.replicate m w).flatten) = (List.replicate m (labels B w)).flatten := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [List.replicate_succ, List.flatten_cons, labels_append]
      rw [show mutateSeq w B = B from hw, ih]

lemma project_repeat (a : Label n) (word : List (Label n)) (m : ℕ) :
    a.project ((List.replicate m word).flatten) = (List.replicate m (a.project word)).flatten := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [List.replicate_succ, List.flatten_cons, Label.project_append, ih]

lemma first_pair_of_power {P : Mat n} {v : Vec n} (hP : IsStrictSource P v) {m : ℕ} (hm : m ≠ 0)
    {d w : List (Fin n)} (h : FiniteLoop (mutateSeq d P) m w) :
    ∃ a : Label n,
      ¬ Label.NoPair ((a.project (labels P d)) ++
        (List.replicate m (a.project (labels (mutateSeq d P) w))).flatten ++
        (a.project (labels P d)).reverse) := by
  obtain ⟨hw, hn, hp⟩ := h
  let wm := (List.replicate m w).flatten
  have hwm : Restores (mutateSeq d P) wm := restores_repeat hw m
  have hr := conjugate_restores (B := P) rfl hwm
  have he : actPerm hr = actPerm (Restores.nil P) := by
    rw [actPerm_conjugate (d := d) rfl hwm, show actPerm hwm = actPerm hw ^ m from
      actPerm_repeat hw m, hp, map_one, actPerm_nil]
  have htr := tr_eq_of_actPerm_eq hP.skew hP.even hr (Restores.nil P) he (strict_mem_kerLat hP)
  have hred := reduces_nil_of_tr hP htr
  have hne : d ++ wm ++ d.reverse ≠ [] := by
    cases m with
    | zero => exact (hm rfl).elim
    | succ m =>
        intro hnil
        have hnw := (FiniteLoop.ne_nil ⟨hw, hn, hp⟩)
        have hlen := congrArg List.length hnil
        simp only [wm, List.replicate_succ, List.flatten_cons, List.length_append, List.length_nil] at hlen
        exact hnw (List.length_eq_zero_iff.mp (by omega))
  obtain ⟨a, pre, post, hpair⟩ := first_cancellation hP.skew hred hne
  have hrestore : mutateSeq wm (mutateSeq d P) = mutateSeq d P := hwm
  simp only [labels_append, mutateSeq_append, hrestore, labels_reverse, Label.project_append, Label.project_reverse] at hpair
  simp only [wm, labels_repeat hw, project_repeat] at hpair
  exact ⟨a, fun hnopair => Label.NoPair.no_adjacent hnopair hpair⟩

/-- Sliding an occurrence past a commuting block realizes a length-preserving principal reduction. -/
lemma expose_front (hB : IsSkew B) {word : List (Fin n)} {a : Label n}
    (h : (a.project (labels B word)).head? = some true) :
    ∃ tail, Reduces B word (a.1 :: tail) ∧ tail.length + 1 = word.length := by
  obtain ⟨pre, post, he, hp⟩ := Label.split_of_project_head h
  have hs : Swaps (labels B word) (a :: (pre ++ post)) := by
    rw [he]
    simpa using (Swaps.move_left a pre (Label.project_eq_nil.mp hp)).append_right post
  have hr := (hs.reduces hB).1
  refine ⟨(pre ++ post).map Prod.fst, hr, ?_⟩
  have e := congrArg List.length he
  simp only [labels_length, List.length_append, List.length_cons, List.length_map] at e ⊢
  omega

lemma expose_end (hB : IsSkew B) {word : List (Fin n)} {a : Label n}
    (h : (a.project (labels B word)).getLast? = some true) :
    ∃ front, Reduces B word (front ++ [a.1]) ∧ front.length + 1 = word.length ∧
      a = edgeLabel (mutateSeq front B) a.1 := by
  obtain ⟨pre, post, he, hp⟩ := Label.split_of_project_last h
  have hs : Swaps (labels B word) ((pre ++ post) ++ [a]) := by
    rw [he]
    simpa [List.append_assoc] using (Swaps.move_right a post (Label.project_eq_nil.mp hp)).append_left pre
  obtain ⟨hr, hl⟩ := hs.reduces hB
  refine ⟨(pre ++ post).map Prod.fst, by simpa using hr, ?_, ?_⟩
  · have e := congrArg List.length he
    simp only [labels_length, List.length_append, List.length_cons, List.length_map] at e ⊢
    omega
  · have e := congrArg List.getLast? hl
    simpa [labels_append, mutateSeq_append] using e.symm

lemma cancel_pair (hB : IsSkew B) {word : List (Fin n)} {a : Label n}
    (h : ¬ Label.NoPair (a.project (labels B word))) :
    ∃ shorter, Reduces B word shorter ∧ shorter.length < word.length := by
  obtain ⟨pre, middle, post, he, hp⟩ := Label.split_of_project_pair h
  have hs : Swaps (labels B word) ((pre ++ middle) ++ a :: a :: post) := by
    rw [he]
    simpa [List.append_assoc] using
      ((Swaps.move_right a middle (Label.project_eq_nil.mp hp)).append_right (a :: post)).append_left pre
  have hr := (hs.reduces hB).1
  simp only [List.map_append, List.map_cons] at hr
  have hc := Step.cancel (B := B) ((pre ++ middle).map Prod.fst) (post.map Prod.fst) a.1
  refine ⟨((pre ++ middle).map Prod.fst) ++ post.map Prod.fst,
    hr.trans' (Reduces.of_step (by simpa using hc)), ?_⟩
  have e := congrArg List.length he
  simp only [labels_length, List.length_append, List.length_cons, List.length_map] at e ⊢
  omega

lemma expose_both (hB : IsSkew B) {word : List (Fin n)} {a : Label n} {pre middle post : List (Label n)}
    (he : labels B word = pre ++ a :: middle ++ a :: post)
    (hp : a.project pre = []) (hq : a.project post = []) :
    ∃ inner, Reduces B word (a.1 :: inner ++ [a.1]) ∧ inner.length < word.length := by
  have hs₁ := (Swaps.move_left a pre (Label.project_eq_nil.mp hp)).append_right (middle ++ a :: post)
  have hs₂ := (Swaps.move_right a post (Label.project_eq_nil.mp hq)).append_left (a :: (pre ++ middle))
  have hs : Swaps (labels B word) (a :: (pre ++ middle ++ post) ++ [a]) := by
    rw [he]
    have hleft : Swaps (pre ++ a :: middle ++ a :: post) (a :: (pre ++ middle ++ a :: post)) := by
      simpa [List.append_assoc] using hs₁
    exact hleft.trans (by simpa [List.append_assoc] using hs₂)
  have hr := (hs.reduces hB).1
  refine ⟨(pre ++ middle ++ post).map Prod.fst, by simpa using hr, ?_⟩
  have e := congrArg List.length he
  simp only [labels_length, List.length_append, List.length_cons, List.length_map] at e ⊢
  omega

lemma FiniteLoop.remove_ends (hB : IsSkew B) {m : ℕ} {inner : List (Fin n)} {i : Fin n}
    (h : FiniteLoop B m (i :: inner ++ [i])) : FiniteLoop (mutate i B) m inner := by
  have hc := h.conjugate_one i
  apply hc.reduce (mutate_isSkew hB)
  have h₁ := Step.cancel (B := mutate i B) [] (inner ++ [i, i]) i
  have h₂ := Step.cancel (B := mutate i B) inner [] i
  exact (Reduces.of_step (by simpa [List.append_assoc] using h₁)).trans'
    (Reduces.of_step (by simpa using h₂))

lemma FiniteLoop.rotate_first (hB : IsSkew B) {m : ℕ} {tail : List (Fin n)} {i : Fin n}
    (h : FiniteLoop B m (i :: tail)) : FiniteLoop (mutate i B) m (tail ++ [i]) := by
  apply (h.conjugate_one i).reduce (mutate_isSkew hB)
  have hc := Step.cancel (B := mutate i B) [] (tail ++ [i]) i
  exact Reduces.of_step (by simpa using hc)

lemma FiniteLoop.rotate_last (hB : IsSkew B) {m : ℕ} {front : List (Fin n)} {i : Fin n}
    (h : FiniteLoop B m (front ++ [i])) : FiniteLoop (mutate i B) m (i :: front) := by
  apply (h.conjugate_one i).reduce (mutate_isSkew hB)
  have hc := Step.cancel (B := mutate i B) (i :: front) [] i
  exact Reduces.of_step (by simpa [List.append_assoc] using hc)

/-- The flip at the marked index can be removed on both sides of a commuting loop. -/
lemma FiniteLoop.cross_commuting (hB : IsSkew B) {m : ℕ} {word : List (Fin n)} {i : Fin n}
    (h : FiniteLoop (mutate i B) m word) {a : Label n} (ha : a = edgeLabel B i)
    (hz : a.project (labels (mutate i B) word) = []) : FiniteLoop B m word := by
  have hc := FiniteLoop.conjugate (by simp : mutateSeq [i] B = mutate i B) h
  have he : labels B ([i] ++ word ++ [i]) = a :: (labels (mutate i B) word) ++ [a] := by
    obtain ⟨hw, _, _⟩ := h
    have hrest : mutateSeq word (mutate i B) = mutate i B := hw
    simp [labels_append, ha, hrest]
  have hs : Swaps (labels B ([i] ++ word ++ [i])) ((labels (mutate i B) word) ++ [a, a]) := by
    rw [he]
    simpa [List.append_assoc] using
      (Swaps.move_right a (labels (mutate i B) word) (Label.project_eq_nil.mp hz)).append_right [a]
  have hr := (hs.reduces hB).1
  simp [ha, edgeLabel] at hr
  apply hc.reduce hB
  apply hr.trans'
  exact Reduces.of_step (by simpa using Step.cancel (B := B) word [] i)

/-- A single occurrence commuting with all the others would reverse a nonzero row. -/
lemma singleton_projection_impossible {P : Mat n} {v : Vec n} (hP : IsStrictSource P v)
    {d word : List (Fin n)} (hw : Restores (mutateSeq d P) word) {a : Label n}
    (h : a.project (labels (mutateSeq d P) word) = [true]) : False := by
  let C := mutateSeq d P
  have hC : IsSkew C := mutateSeq_isSkew d hP.skew
  obtain ⟨pre, post, he, hp, hq⟩ := Label.split_single h
  have hs : Swaps (labels C word) (a :: (pre ++ post)) := by
    rw [he]
    simpa using (Swaps.move_left a pre (Label.project_eq_nil.mp hp)).append_right post
  obtain ⟨hr, hl⟩ := hs.reduces hC
  let tail := (pre ++ post).map Prod.fst
  have hrest : mutateSeq (a.1 :: tail) C = C := (reduces_matrix hC hr).symm.trans hw
  have htail : labels (mutate a.1 C) tail = pre ++ post := by
    exact List.cons.inj hl |>.2
  have hzero : a.project (labels (mutate a.1 C) tail) = [] := by simp [htail, hp, hq]
  obtain ⟨j, hj⟩ := row_ne_zero_of_strict hP d a.1
  have hz := row_unchanged (mutate_isSkew hC) a hzero j
  have heq : mutateSeq tail (mutate a.1 C) = C := hrest
  rw [heq, mutate_apply_k_left] at hz
  exact hj (by change C a.1 j = 0; omega)

lemma previous_base {P : Mat n} (hP : IsSkew P) {d : List (Fin n)} {a : Label n}
    (hd : (a.project (labels P d)).getLast? = some true) :
    ∃ d', d'.length < d.length ∧ mutate a.1 (mutateSeq d' P) = mutateSeq d P ∧
      a = edgeLabel (mutateSeq d' P) a.1 := by
  obtain ⟨d', hr, hlen, ha⟩ := expose_end hP hd
  exact ⟨d', by omega, by simpa [mutateSeq_append] using (reduces_matrix hP hr).symm, ha⟩

/-- A minimally long representative of a nontrivial finite-order action cannot have a shortest path
from the strict source to its base. -/
lemma no_minimal_loop {P : Mat n} {v : Vec n} (hP : IsStrictSource P v) {m : ℕ} (hm : m ≠ 0)
    {d w : List (Fin n)} (h : FiniteLoop (mutateSeq d P) m w)
    (hW : ∀ d' w', FiniteLoop (mutateSeq d' P) m w' → w.length ≤ w'.length)
    (hD : ∀ d' w', FiniteLoop (mutateSeq d' P) m w' → w'.length = w.length → d.length ≤ d'.length) :
    False := by
  have hC : IsSkew (mutateSeq d P) := mutateSeq_isSkew d hP.skew
  obtain ⟨a, hp⟩ := first_pair_of_power hP hm h
  rcases Label.pair_cases hm hp with hd | hw | hends | hdl | hld | hall
  · -- A pair within the path can be deleted.
    obtain ⟨d', hr, hlen⟩ := cancel_pair hP.skew hd
    have ht : FiniteLoop (mutateSeq d' P) m w := by rw [← reduces_matrix hP.skew hr]; exact h
    exact (not_lt_of_ge (hD d' w ht rfl)) hlen
  · -- A pair within one copy of the loop shortens the loop at its current base.
    obtain ⟨w', hr, hlen⟩ := cancel_pair hC hw
    exact (not_lt_of_ge (hW d w' (h.reduce hC hr))) hlen
  · -- Marks at both ends of the loop either give two end letters or a single commuting one.
    rcases Label.split_ends hends.2 hends.1 with hsingle | ⟨pre, inner, post, he, hf, hl⟩
    · obtain ⟨hw, _, _⟩ := h
      exact singleton_projection_impossible hP hw hsingle
    · obtain ⟨w', hr, hlen⟩ := expose_both hC he hf hl
      have ht := (h.reduce hC hr).remove_ends hC
      have ht' : FiniteLoop (mutateSeq (d ++ [a.1]) P) m w' := by
        simpa [mutateSeq_append] using ht
      exact (not_lt_of_ge (hW (d ++ [a.1]) w' ht')) hlen
  · -- The last marked letter of the path and first marked letter of the loop can be rotated away.
    obtain ⟨d', hlen, he, _⟩ := previous_base hP.skew hdl.1
    obtain ⟨tail, hr, hlen'⟩ := expose_front hC hdl.2
    have ht := (h.reduce hC hr).rotate_first hC
    rw [← he, mutate_mutate] at ht
    have hsame : (tail ++ [a.1]).length = w.length := by simpa using hlen'
    exact (not_lt_of_ge (hD d' (tail ++ [a.1]) ht hsame)) hlen
  · -- The reverse-path boundary similarly rotates the last letter of the loop.
    have hd : (a.project (labels P d)).getLast? = some true := by
      simpa only [List.head?_reverse] using hld.2
    obtain ⟨d', hlen, he, _⟩ := previous_base hP.skew hd
    obtain ⟨front, hr, hlen'⟩ := expose_end hC hld.1
    have ht := (h.reduce hC hr).rotate_last hC
    rw [← he, mutate_mutate] at ht
    have hsame : (a.1 :: front).length = w.length := by simpa using hlen'.1
    exact (not_lt_of_ge (hD d' (a.1 :: front) ht hsame)) hlen
  · -- When the entire loop commutes with the marked letter, it can be read at the earlier base.
    obtain ⟨d', hlen, he, ha⟩ := previous_base hP.skew hall.2.1
    have ht : FiniteLoop (mutate a.1 (mutateSeq d' P)) m w := by rwa [he]
    have hz : a.project (labels (mutate a.1 (mutateSeq d' P)) w) = [] := by rw [he]; exact hall.1
    have hw' := ht.cross_commuting (mutateSeq_isSkew d' hP.skew) ha hz
    exact (not_lt_of_ge (hD d' w hw' rfl)) hlen

/-- Among such loops one can minimize the loop length, then the length of a path to its base. -/
lemma exists_minimal_loop {P : Mat n} {m : ℕ}
    (h : ∃ d w, FiniteLoop (mutateSeq d P) m w) :
    ∃ d w, FiniteLoop (mutateSeq d P) m w ∧
      (∀ d' w', FiniteLoop (mutateSeq d' P) m w' → w.length ≤ w'.length) ∧
      (∀ d' w', FiniteLoop (mutateSeq d' P) m w' → w'.length = w.length → d.length ≤ d'.length) := by
  classical
  have hW : ∃ l, ∃ d w, w.length = l ∧ FiniteLoop (mutateSeq d P) m w := by
    obtain ⟨d, w, hw⟩ := h
    exact ⟨w.length, d, w, rfl, hw⟩
  let l := Nat.find hW
  have hD : ∃ j, ∃ d w, d.length = j ∧ w.length = l ∧ FiniteLoop (mutateSeq d P) m w := by
    obtain ⟨d, w, hw, hloop⟩ := Nat.find_spec hW
    exact ⟨d.length, d, w, rfl, hw, hloop⟩
  obtain ⟨d, w, hd, hw, hloop⟩ := Nat.find_spec hD
  refine ⟨d, w, hloop, ?_, ?_⟩
  · intro d' w' hw'
    rw [hw]
    exact Nat.find_min' hW (show ∃ d w, w.length = w'.length ∧ FiniteLoop (mutateSeq d P) m w from
      ⟨d', w', rfl, hw'⟩)
  · intro d' w' hloop' hw'
    rw [hd]
    exact Nat.find_min' hD (show ∃ d w, d.length = d'.length ∧ w.length = l ∧
      FiniteLoop (mutateSeq d P) m w from ⟨d', w', rfl, hw'.trans hw, hloop'⟩)

end Torsion

open Torsion

/-- Every element of finite order in a strict source's restoring group is the identity. -/
theorem restoringGroup_eq_one_of_pow_eq_one {n : ℕ} {P : Mat n} {v : Vec n}
    (hP : IsStrictSource P v) {g : restoringGroup P} {m : ℕ} (hm : m ≠ 0) (hg : g ^ m = 1) : g = 1 := by
  by_contra hnontrivial
  have hstart : FiniteLoop P m (word g) := by
    refine ⟨word_restores g, ?_, ?_⟩
    · rw [actPerm_word]
      exact fun he => hnontrivial (Subtype.ext he)
    · rw [actPerm_word]
      exact congrArg Subtype.val hg
  obtain ⟨d, w, h, hW, hD⟩ := exists_minimal_loop (P := P) ⟨[], word g, hstart⟩
  exact no_minimal_loop hP hm h hW hD

/-- Corank two strict sources have cyclic restoring group. -/
theorem restoringGroup_cyclic_of_corank_two {n : ℕ} {P : Mat n} {v : Vec n}
    (hP : IsStrictSource P v) (hc : Module.finrank ℤ (kerLat P) = 2) : IsCyclic (restoringGroup P) := by
  obtain ⟨H, hcyc, -, hout⟩ := corank_two_structure hP hc
  have htop : H = ⊤ := by
    rw [eq_top_iff]
    intro g _
    by_contra hg
    have he := restoringGroup_eq_one_of_pow_eq_one hP (g := g) (m := 2) (by decide)
      (by rw [pow_two]; exact hout g hg)
    exact hg (he ▸ H.one_mem)
  subst htop
  exact isCyclic_of_surjective (Subgroup.topEquiv : (⊤ : Subgroup (restoringGroup P)) ≃* _).toMonoidHom
    (Subgroup.topEquiv).surjective

/-- The restoring group in corank two is trivial or infinite cyclic. -/
theorem restoringGroup_trivial_or_infinite_cyclic_of_corank_two {n : ℕ} {P : Mat n} {v : Vec n}
    (hP : IsStrictSource P v) (hc : Module.finrank ℤ (kerLat P) = 2) :
    Subsingleton (restoringGroup P) ∨ Nonempty (Multiplicative ℤ ≃* restoringGroup P) := by
  classical
  by_cases hsub : Subsingleton (restoringGroup P)
  · exact Or.inl hsub
  · right
    haveI : IsCyclic (restoringGroup P) := restoringGroup_cyclic_of_corank_two hP hc
    haveI : Infinite (restoringGroup P) := by
      apply not_finite_iff_infinite.mp
      intro hfin
      haveI : Finite (restoringGroup P) := hfin
      have hone (g : restoringGroup P) : g = 1 :=
        restoringGroup_eq_one_of_pow_eq_one hP (isOfFinOrder_of_finite g).orderOf_pos.ne'
          (pow_orderOf_eq_one g)
      exact hsub ⟨fun g h => (hone g).trans (hone h).symm⟩
    exact ⟨intCyclicMulEquiv⟩

end Restoring
