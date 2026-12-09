import QuiverMutation.Restoring.Moves
import Mathlib.Data.List.Chain

/-!
# Words for the torsion argument

An edge label records its index and the zeros in its principal row. These labels retain the
information needed to decide whether two consecutive mutations can be exchanged. A Boolean
projection detects a pair of identical labels separated only by commuting letters.
-/

namespace Restoring.Torsion

open QuiverMutation Matrix Tang KDesc

abbrev Label (n : ℕ) := Fin n × (Fin n → Bool)

namespace Label

variable {n : ℕ}

/-- Two labels certify a commutation when both record a zero at the other's index. -/
def Commutes (a b : Label n) : Prop := a.1 ≠ b.1 ∧ a.2 b.1 = true ∧ b.2 a.1 = true

instance (a b : Label n) : Decidable (Commutes a b) := by
  unfold Commutes
  infer_instance

lemma Commutes.symm {a b : Label n} (h : Commutes a b) : Commutes b a :=
  ⟨Ne.symm h.1, h.2.2, h.2.1⟩

lemma not_commutes_self (a : Label n) : ¬ Commutes a a := fun h => h.1 rfl

/-- Discard letters commuting with `a`. Of the remaining letters, mark `a` by `true`. -/
noncomputable def projectLetter (a b : Label n) : Option Bool := by
  classical
  exact if Commutes a b then none else some (decide (b = a))

noncomputable def project (a : Label n) (word : List (Label n)) : List Bool :=
  word.filterMap (projectLetter a)

@[simp] lemma projectLetter_self (a : Label n) : projectLetter a a = some true := by
  classical
  simp [projectLetter, not_commutes_self]

lemma projectLetter_eq_none {a b : Label n} : projectLetter a b = none ↔ Commutes a b := by
  classical
  by_cases h : Commutes a b <;> simp [projectLetter, h]

lemma projectLetter_eq_true {a b : Label n} : projectLetter a b = some true ↔ b = a := by
  classical
  constructor
  · intro h
    by_cases hb : Commutes a b <;> simp_all [projectLetter]
  · rintro rfl
    exact projectLetter_self _

@[simp] lemma project_nil (a : Label n) : project a [] = [] := rfl

@[simp] lemma project_append (a : Label n) (word next : List (Label n)) :
    project a (word ++ next) = project a word ++ project a next := List.filterMap_append

@[simp] lemma project_reverse (a : Label n) (word : List (Label n)) :
    project a word.reverse = (project a word).reverse := List.filterMap_reverse

lemma project_eq_nil {a : Label n} {word : List (Label n)} :
    project a word = [] ↔ ∀ b ∈ word, Commutes a b := by
  simp [project, projectLetter_eq_none]

@[simp] lemma project_cons_self (a : Label n) (word : List (Label n)) :
    project a (a :: word) = true :: project a word := by
  simp [project]

/-- The first marked letter of a projection can be moved past the discarded prefix. -/
lemma split_of_project_head {a : Label n} : ∀ {word : List (Label n)},
    (project a word).head? = some true →
    ∃ pre post, word = pre ++ a :: post ∧ project a pre = [] := by
  intro word
  induction word with
  | nil => simp
  | cons b word ih =>
      change (List.filterMap (projectLetter a) (b :: word)).head? = _ → _
      cases hb : projectLetter a b with
      | none =>
          rw [List.filterMap_cons_none hb]
          intro h
          obtain ⟨pre, post, hp, hzero⟩ := ih h
          refine ⟨b :: pre, post, by simp [hp], ?_⟩
          exact (List.filterMap_cons_none hb).trans hzero
      | some v =>
          rw [List.filterMap_cons_some hb]
          intro h
          have hv : v = true := Option.some.inj h
          subst v
          have hba := projectLetter_eq_true.mp hb
          subst b
          exact ⟨[], word, rfl, rfl⟩

lemma split_of_project_last {a : Label n} {word : List (Label n)}
    (h : (project a word).getLast? = some true) :
    ∃ pre post, word = pre ++ a :: post ∧ project a post = [] := by
  have hr : (project a word.reverse).head? = some true := by
    rw [project_reverse, List.head?_reverse, h]
  obtain ⟨pre, post, hp, hzero⟩ := split_of_project_head hr
  refine ⟨post.reverse, pre.reverse, ?_, by simp [hzero]⟩
  have := congrArg List.reverse hp
  simpa [List.reverse_append, List.reverse_cons, List.append_assoc] using this

lemma split_of_project_append {a : Label n} {word : List (Label n)} {left right : List Bool}
    (h : project a word = left ++ right) :
    ∃ pre post, word = pre ++ post ∧ project a pre = left ∧ project a post = right :=
  List.filterMap_eq_append_iff.mp h

/-- Two consecutive marks must not both be `true`. -/
def Separates (x y : Bool) : Prop := ¬ (x = true ∧ y = true)

abbrev NoPair (word : List Bool) : Prop := word.IsChain Separates

lemma Separates.symm {x y : Bool} (h : Separates x y) : Separates y x :=
  fun h' => h ⟨h'.2, h'.1⟩

lemma noPair_reverse {word : List Bool} (h : NoPair word) : NoPair word.reverse := by
  rw [NoPair, List.isChain_reverse]
  exact h.imp (fun _ _ he => he.symm)

lemma NoPair.no_adjacent {word pre post : List Bool} (h : NoPair word)
    (hw : word = pre ++ true :: true :: post) : False := by
  rw [hw] at h
  exact h.right_of_append.rel_head ⟨rfl, rfl⟩

/-- Failure of the Boolean test exhibits a pair of consecutive marks. -/
lemma exists_pair_of_not_noPair {word : List Bool} (h : ¬ NoPair word) :
    ∃ pre post, word = pre ++ true :: true :: post := by
  induction word with
  | nil => exact False.elim (h .nil)
  | cons x word ih =>
      by_cases ht : NoPair word
      · rw [NoPair, List.isChain_cons] at h
        have hbad : ¬ ∀ y ∈ word.head?, Separates x y := fun he => h ⟨he, ht⟩
        push Not at hbad
        obtain ⟨y, hy, hxy⟩ := hbad
        obtain ⟨hx, hytrue⟩ : x = true ∧ y = true := of_not_not hxy
        subst x y
        exact ⟨[], word.tail, by simpa only [List.nil_append] using congrArg (List.cons true) (List.cons_head?_tail hy).symm⟩
      · obtain ⟨pre, post, hp⟩ := ih ht
        exact ⟨x :: pre, post, by simp [hp]⟩

/-- Decode consecutive marks into a word factor whose interior letters commute with the endpoints. -/
lemma split_of_project_pair {a : Label n} {word : List (Label n)}
    (h : ¬ NoPair (project a word)) :
    ∃ pre middle post, word = pre ++ a :: middle ++ a :: post ∧ project a middle = [] := by
  obtain ⟨marks, rest, hmark⟩ := exists_pair_of_not_noPair h
  obtain ⟨start, tail, he, _, ht⟩ := split_of_project_append hmark
  obtain ⟨p, after, haf, hp⟩ := split_of_project_head (a := a) (word := tail) (by simp [ht])
  have ha : project a after = true :: rest := by
    simpa [haf, hp] using ht
  obtain ⟨middle, post, hafter, hmiddle⟩ :=
    split_of_project_head (a := a) (word := after) (by simp [ha])
  exact ⟨start ++ p, middle, post, by simp [he, haf, hafter, List.append_assoc], hmiddle⟩

/-- A word projected to a single mark has one occurrence flanked by commuting letters. -/
lemma split_single {a : Label n} {word : List (Label n)} (h : project a word = [true]) :
    ∃ pre post, word = pre ++ a :: post ∧ project a pre = [] ∧ project a post = [] := by
  obtain ⟨pre, post, hw, hp⟩ := split_of_project_head (a := a) (word := word) (by simp [h])
  exact ⟨pre, post, hw, hp, by simpa [hw, hp] using h⟩

/-- If both ends are marked, either there is only one mark or both endpoints can be exposed. -/
lemma split_ends {a : Label n} {word : List (Label n)}
    (hhead : (project a word).head? = some true) (hlast : (project a word).getLast? = some true) :
    project a word = [true] ∨
      ∃ pre middle post, word = pre ++ a :: middle ++ a :: post ∧
        project a pre = [] ∧ project a post = [] := by
  obtain ⟨pre, tail, hw, hp⟩ := split_of_project_head hhead
  by_cases ht : project a tail = []
  · left
    simp [hw, hp, ht]
  · have hl : (project a tail).getLast? = some true := by
      rw [hw, project_append, hp, List.nil_append, project_cons_self] at hlast
      cases he : project a tail with
      | nil => exact (ht he).elim
      | cons b rest => simpa [he] using hlast
    obtain ⟨middle, post, hm, hz⟩ := split_of_project_last hl
    exact Or.inr ⟨pre, middle, post, by simp [hw, hm], hp, hz⟩

/-- The two marks at the boundary of a concatenation. -/
def BoundaryPair (left right : List Bool) : Prop :=
  left.getLast? = some true ∧ right.head? = some true

lemma noPair_append {left right : List Bool} (hl : NoPair left) (hr : NoPair right)
    (h : ¬ BoundaryPair left right) : NoPair (left ++ right) := by
  apply hl.append hr
  rintro x hx y hy ⟨rfl, rfl⟩
  exact h ⟨hx, hy⟩

lemma noPair_repeat (m : ℕ) {loop : List Bool} (hl : NoPair loop) (h : ¬ BoundaryPair loop loop) :
    NoPair ((List.replicate m loop).flatten) := by
  induction m with
  | zero => exact .nil
  | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons]
      apply noPair_append hl ih
      by_cases hk : k = 0
      · simp [hk, BoundaryPair]
      · rwa [BoundaryPair, List.head?_flatten_replicate hk]

/-- A pair in the repeated word occurs in one block or at one of the listed boundaries. -/
lemma pair_cases {path loop : List Bool} {m : ℕ} (hm : m ≠ 0)
    (h : ¬ NoPair (path ++ (List.replicate m loop).flatten ++ path.reverse)) :
    ¬ NoPair path ∨ ¬ NoPair loop ∨ BoundaryPair loop loop ∨ BoundaryPair path loop ∨
      BoundaryPair loop path.reverse ∨ (loop = [] ∧ BoundaryPair path path.reverse) := by
  classical
  by_contra hcases
  push Not at hcases
  obtain ⟨hp, hl, hll, hpl, hlp, hpp⟩ := hcases
  have hpr := noPair_reverse hp
  by_cases he : loop = []
  · apply h
    simp only [he, List.flatten_replicate_nil, List.append_nil]
    exact noPair_append hp hpr (fun hpair => hpp he hpair)
  · apply h
    refine noPair_append (noPair_append hp (noPair_repeat m hl hll) ?_) hpr ?_
    · rwa [BoundaryPair, List.head?_flatten_replicate hm]
    · have hne : (List.replicate m loop).flatten ≠ [] := by
        have hhead := List.head?_flatten_replicate hm loop
        exact fun he' => he (List.head?_eq_none_iff.mp (hhead ▸ (he' ▸ rfl)))
      rw [BoundaryPair, List.getLast?_append_of_ne_nil path hne, List.getLast?_flatten_replicate hm]
      exact hlp

end Label

variable {n : ℕ}

/-- The current row contributes only its zero pattern to the label. -/
def edgeLabel (B : Mat n) (i : Fin n) : Label n := (i, fun j => decide (B i j = 0))

/-- Label the edges of a word by their successive principal rows. -/
def labels (B : Mat n) : List (Fin n) → List (Label n)
  | [] => []
  | i :: word => edgeLabel B i :: labels (mutate i B) word

@[simp] lemma labels_nil (B : Mat n) : labels B [] = [] := rfl

@[simp] lemma labels_cons (B : Mat n) (i : Fin n) (word : List (Fin n)) :
    labels B (i :: word) = edgeLabel B i :: labels (mutate i B) word := rfl

@[simp] lemma labels_length (B : Mat n) (word : List (Fin n)) :
    (labels B word).length = word.length := by
  induction word generalizing B with
  | nil => rfl
  | cons i word ih => simp [ih]

@[simp] lemma labels_indices (B : Mat n) (word : List (Fin n)) :
    (labels B word).map Prod.fst = word := by
  induction word generalizing B with
  | nil => rfl
  | cons i word ih => simp [edgeLabel, ih]

lemma labels_append (B : Mat n) (word next : List (Fin n)) :
    labels B (word ++ next) = labels B word ++ labels (mutateSeq word B) next := by
  induction word generalizing B with
  | nil => simp
  | cons i word ih => simp [ih]

@[simp] lemma edgeLabel_mutate_same (B : Mat n) (i : Fin n) :
    edgeLabel (mutate i B) i = edgeLabel B i := by
  refine Prod.ext ?_ ?_
  · rfl
  funext j
  change decide (mutate i B i j = 0) = decide (B i j = 0)
  rw [mutate_apply_k_left]
  simp

lemma edgeLabel_mutate_of_zero {B : Mat n} {i j : Fin n} (hij : i ≠ j) (hz : B j i = 0) :
    edgeLabel (mutate i B) j = edgeLabel B j := by
  refine Prod.ext ?_ ?_
  · rfl
  funext l
  change decide (mutate i B j l = 0) = decide (B j l = 0)
  rw [mutate_eq_gmutate, gmutate_row_of_zero hij hz]

lemma labels_reverse (B : Mat n) (word : List (Fin n)) :
    labels (mutateSeq word B) word.reverse = (labels B word).reverse := by
  induction word generalizing B with
  | nil => simp
  | cons i word ih =>
      simp [List.reverse_cons, labels_append, ih]

/-- A commutation of two neighboring labels, with arbitrary surrounding words. -/
inductive Swap : List (Label n) → List (Label n) → Prop
  | adj (pre post : List (Label n)) (a b : Label n) (h : a.Commutes b) :
      Swap (pre ++ a :: b :: post) (pre ++ b :: a :: post)

abbrev Swaps (u w : List (Label n)) : Prop := Relation.ReflTransGen Swap u w

lemma Swap.append_left {u w : List (Label n)} (h : Swap u w) (pre : List (Label n)) :
    Swap (pre ++ u) (pre ++ w) := by
  cases h with
  | adj p q a b hab => simpa [List.append_assoc] using Swap.adj (pre ++ p) q a b hab

lemma Swap.append_right {u w : List (Label n)} (h : Swap u w) (post : List (Label n)) :
    Swap (u ++ post) (w ++ post) := by
  cases h with
  | adj p q a b hab => simpa using Swap.adj p (q ++ post) a b hab

lemma Swaps.append_left {u w : List (Label n)} (h : Swaps u w) (pre : List (Label n)) :
    Swaps (pre ++ u) (pre ++ w) := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact .tail ih (he.append_left pre)

lemma Swaps.append_right {u w : List (Label n)} (h : Swaps u w) (post : List (Label n)) :
    Swaps (u ++ post) (w ++ post) := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact .tail ih (he.append_right post)

lemma Swaps.move_right (a : Label n) (block : List (Label n)) (h : ∀ b ∈ block, a.Commutes b) :
    Swaps (a :: block) (block ++ [a]) := by
  induction block with
  | nil => exact .refl
  | cons b block ih =>
      have hab := h b List.mem_cons_self
      have hs : Swap (a :: b :: block) (b :: a :: block) := Swap.adj [] block a b hab
      have hi := (ih (fun c hc => h c (List.mem_cons_of_mem b hc))).append_left [b]
      exact (Relation.ReflTransGen.single hs).trans hi

lemma Swaps.move_left (a : Label n) (block : List (Label n)) (h : ∀ b ∈ block, a.Commutes b) :
    Swaps (block ++ [a]) (a :: block) := by
  induction block with
  | nil => exact .refl
  | cons b block ih =>
      have hab := h b List.mem_cons_self
      have hi := (ih (fun c hc => h c (List.mem_cons_of_mem b hc))).append_left [b]
      have hs : Swap (b :: a :: block) (a :: b :: block) := Swap.adj [] block b a hab.symm
      exact .tail hi hs

lemma Swap.project_eq {u w : List (Label n)} (h : Swap u w) (a : Label n) :
    Label.project a u = Label.project a w := by
  classical
  cases h with
  | adj pre post b c hc =>
      simp only [Label.project_append]
      congr 1
      by_cases hb : b = a
      · subst b
        have hz := Label.projectLetter_eq_none.mpr hc
        simp [Label.project, hz]
      by_cases hca : c = a
      · subst c
        have hz := Label.projectLetter_eq_none.mpr hc.symm
        simp [Label.project, hz]
      change List.filterMap (Label.projectLetter a) (b :: c :: post) = _
      by_cases h₁ : a.Commutes b <;> by_cases h₂ : a.Commutes c <;>
        simp [Label.projectLetter, h₁, h₂, hb, hca, Label.project]

/-- Swapping labels can be implemented on the underlying principal word. -/
lemma Swap.step {B : Mat n} (hB : IsSkew B) {u w : List (Fin n)} {next : List (Label n)}
    (h : Swap (labels B u) next) (hw : w = next.map Prod.fst) :
    Step B u w ∧ labels B w = next := by
  generalize he : labels B u = ls at h
  cases h with
  | adj pre post a b hab =>
      have hu : u = pre.map Prod.fst ++ a.1 :: b.1 :: post.map Prod.fst := by
        simpa using congrArg (List.map Prod.fst) he
      let C := mutateSeq (pre.map Prod.fst) B
      have hex : labels B (pre.map Prod.fst) ++ edgeLabel C a.1 ::
          edgeLabel (mutate a.1 C) b.1 :: labels (mutate b.1 (mutate a.1 C)) (post.map Prod.fst) =
          pre ++ a :: b :: post := by simpa [hu, labels_append, C] using he
      have hsplit : labels B (pre.map Prod.fst) = pre ∧
          edgeLabel C a.1 :: edgeLabel (mutate a.1 C) b.1 ::
            labels (mutate b.1 (mutate a.1 C)) (post.map Prod.fst) = a :: b :: post := by
        apply List.append_inj hex
        simp
      obtain ⟨hapre, heq, hbeq, hpost⟩ := by simpa using hsplit
      have hzero : C a.1 b.1 = 0 := by
        have hz := congrArg (fun label : Label n => label.2 b.1) heq
        change decide (C a.1 b.1 = 0) = a.2 b.1 at hz
        rw [hab.2.1] at hz
        exact of_decide_eq_true hz
      have hzero' : C b.1 a.1 = 0 := by
        have hC : IsSkew C := mutateSeq_isSkew (pre.map Prod.fst) hB
        rw [hC a.1 b.1, hzero, neg_zero]
      have hne := hab.1
      have hc : mutate b.1 (mutate a.1 C) = mutate a.1 (mutate b.1 C) := by
        simpa [mutate_eq_gmutate] using gmutate_comm hne hzero hzero'
      constructor
      · rw [hu, hw]
        simp only [List.map_append, List.map_cons]
        apply Step.comm
        simpa [C, mutateSeq_eq_gmutateSeq] using hzero
      · rw [hw]
        simp only [List.map_append, List.map_cons, labels_append, labels_cons]
        change labels B (pre.map Prod.fst) ++ edgeLabel C b.1 :: edgeLabel (mutate b.1 C) a.1 ::
          labels (mutate a.1 (mutate b.1 C)) (post.map Prod.fst) = pre ++ b :: a :: post
        rw [edgeLabel_mutate_of_zero (Ne.symm hne) hzero, ← hc, hpost, hapre, heq]
        rw [edgeLabel_mutate_of_zero hne hzero'] at hbeq
        rw [hbeq]

lemma Swaps.reduces {B : Mat n} (hB : IsSkew B) {u : List (Fin n)} {next : List (Label n)}
    (h : Swaps (labels B u) next) :
    Reduces B u (next.map Prod.fst) ∧ labels B (next.map Prod.fst) = next := by
  generalize he : labels B u = ls at h
  induction h with
  | refl =>
      subst ls
      rw [labels_indices]
      exact ⟨Reduces.refl' B _, rfl⟩
  | tail _ hs ih =>
      obtain ⟨hr, hl⟩ := ih
      rw [← hl] at hs
      exact ⟨hr.trans' (Reduces.of_step (hs.step hB rfl).1), (hs.step hB rfl).2⟩

/-- A reduction of principal words certifies a pair in a Boolean projection of its input. -/
lemma first_cancellation {B : Mat n} (hB : IsSkew B) {word : List (Fin n)}
    (hred : Reduces B word []) (hne : word ≠ []) :
    ∃ a pre post, Label.project a (labels B word) = pre ++ true :: true :: post := by
  have key {output : List (Fin n)} (h : Reduces B word output) :
      word.length = output.length ∧ (∀ a, Label.project a (labels B word) =
        Label.project a (labels B output)) ∨
      ∃ a pre post, Label.project a (labels B word) = pre ++ true :: true :: post := by
    induction h with
    | refl => exact Or.inl ⟨rfl, fun _ => rfl⟩
    | tail _ hstep ih =>
        rcases ih with ⟨hlen, hproj⟩ | hp
        · cases hstep with
          | cancel pre post i =>
              right
              let a := edgeLabel (mutateSeq pre B) i
              refine ⟨a, Label.project a (labels B pre),
                Label.project a (labels (mutateSeq pre B) post), ?_⟩
              rw [hproj]
              simp [labels_append, a]
          | comm pre post i j hz =>
              left
              rw [← mutateSeq_eq_gmutateSeq] at hz
              set C := mutateSeq pre B
              have hC : IsSkew C := mutateSeq_isSkew pre hB
              have hji : C j i = 0 := by rw [hC i j, hz, neg_zero]
              refine ⟨by simpa using hlen, fun a => ?_⟩
              rw [hproj a]
              by_cases hij : i = j
              · subst j
                rfl
              have ha : (edgeLabel C i).Commutes (edgeLabel C j) := by
                simp [Label.Commutes, edgeLabel, hij, hz, hji]
              have heq : mutate j (mutate i C) = mutate i (mutate j C) := by
                simpa [mutate_eq_gmutate] using gmutate_comm hij hz hji
              have hswap := Swap.project_eq (Swap.adj (labels B pre) (labels (mutate i (mutate j C)) post)
                (edgeLabel C i) (edgeLabel C j) ha) a
              simpa [labels_append, ← heq, edgeLabel_mutate_of_zero hij hji,
                edgeLabel_mutate_of_zero (Ne.symm hij) hz, C] using hswap
        · exact Or.inr hp
  rcases key hred with ⟨hlen, _⟩ | hp
  · exact False.elim (hne (List.length_eq_zero_iff.mp hlen))
  · exact hp

/-- A word consisting of mutations commuting with `a` preserves the entire row at `a`'s index. -/
lemma row_unchanged {B : Mat n} (hB : IsSkew B) (a : Label n) {word : List (Fin n)}
    (h : a.project (labels B word) = []) (j : Fin n) :
    mutateSeq word B a.1 j = B a.1 j := by
  induction word generalizing B with
  | nil => rfl
  | cons i word ih =>
      have hcomm := Label.project_eq_nil.mp h (edgeLabel B i) (by simp)
      have htail : a.project (labels (mutate i B) word) = [] :=
        Label.project_eq_nil.mpr (fun b hb => Label.project_eq_nil.mp h b (by simp [hb]))
      have hzero : B i a.1 = 0 := of_decide_eq_true hcomm.2.2
      have hzero' : B a.1 i = 0 := by rw [hB i a.1, hzero, neg_zero]
      rw [mutateSeq_cons, ih (mutate_isSkew hB) htail, mutate_eq_gmutate,
        gmutate_row_of_zero (k := i) (Ne.symm hcomm.1) hzero']

end Restoring.Torsion
