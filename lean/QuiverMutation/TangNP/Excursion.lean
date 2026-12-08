import QuiverMutation.TangNP.Growth

/-!
# Excursions return to their start (Tang §9, the block argument)

Tang (hexagon:2611.00163), §9, "Growth away from the control and output cubes", second paragraph:
"Start at a matrix of this form and take a mutation in an `O_j` or `I_j` class. Until the path returns
to its starting matrix, it can be represented by a nonempty word of the growth moves just described
... Maintain a list of blocks, each a nonempty subset of one ordered class at the state before the
block ... Each cancellation and commutation is an identity on the entire matrix, including the data
rows."

* `blockGS`: the growth form after a block of commuting moves in one ordered class;
  `block_lemma`: a block preserves the form, and absolute entries grow.
* `ValidL`, `rep_GF`: a list of blocks represents a growth path.
* **`excursion`**: if the start `s` (full matrix, principal block `V`, frozen rows `D`) is in growth form
  (up to the global sign `ε`), the first letter lies in an ordered class, and a property `Big` that is
  monotone in the absolute principal entries holds after the first move (or already at `s`), then any
  word ending at a matrix without `Big` returns to `s` exactly at some nonempty prefix.
-/

namespace TangNP

open QuiverMutation Matrix Tang

variable {V : Type*} [DecidableEq V]

/-- A growth form's data: levels, `μ`, `υ`, `τ`. -/
structure GS (V : Type*) where
  ℓ : V → ℤ
  μ : ℤ
  υ : ℤ
  τ : ℤ

/-- The growth form of `P` with data `g`. -/
def GS.Holds (g : GS V) (P : Matrix V V ℤ) : Prop := GF P g.ℓ g.μ g.υ g.τ

/-- The data after a block `B` of moves in the ordered class of level `lam`. -/
def blockGS (g : GS V) (lam : ℤ) (B : List V) : GS V :=
  if lam < g.υ then ⟨fun x => if x ∈ B then g.μ - 1 else g.ℓ x, g.μ - 1, lam, g.τ⟩
  else ⟨fun x => if x ∈ B then g.μ else if g.ℓ x = g.μ then g.τ + 1 else g.ℓ x, g.μ, lam, g.τ + 1⟩

/-- `B` is a valid block at `g` of level `lam`. -/
def ValidB (g : GS V) (lam : ℤ) (B : List V) : Prop :=
  B ≠ [] ∧ B.Nodup ∧ g.μ < lam ∧ lam ≠ g.υ ∧ ∀ x ∈ B, g.ℓ x = lam

/-- A sequence of `U`-moves. -/
theorem GF.U_moves {P : Matrix V V ℤ} {ℓ : V → ℤ} {μ υ τ : ℤ} :
    ∀ (L : List V), GIsSkew P → GF P ℓ μ υ τ → L.Nodup → (∀ x ∈ L, ℓ x = υ) →
      GF (gmutateSeq L P) (fun x => if x ∈ L then μ else ℓ x) μ υ τ ∧
        AbsLe P (gmutateSeq L P)
  | [], hP, hG, _, _ => by simpa using ⟨hG, AbsLe.refl P⟩
  | x :: L, hP, hG, hnd, hL => by
    obtain ⟨hG1, hA1⟩ := hG.gmutate_U hP (hL x (by simp))
    have hx : x ∉ L := (List.nodup_cons.1 hnd).1
    have hL' : ∀ y ∈ L, (fun z => if z = x then μ else ℓ z) y = υ := by
      intro y hy
      have : y ≠ x := fun e => hx (e ▸ hy)
      simp [this, hL y (by simp [hy])]
    obtain ⟨hG2, hA2⟩ := GF.U_moves L (hP.gmutate x) hG1 (List.nodup_cons.1 hnd).2 hL'
    refine ⟨?_, hA1.trans hA2⟩
    rw [gmutateSeq_cons]
    convert hG2 using 2
    rename_i z
    by_cases h1 : z = x
    · subst h1; simp
    · simp [h1]

lemma GF.indep_level {P : Matrix V V ℤ} {ℓ : V → ℤ} {μ υ τ : ℤ} (hG : GF P ℓ μ υ τ) (lam : ℤ) :
    Indep (fun x => ℓ x = lam) P := fun x y hx hy => hG.same x y (hx.trans hy.symm)

/-- **The block lemma**: a valid block preserves the growth form and enlarges absolute entries; the
same holds starting from any single move of the block. -/
theorem block_lemma {P : Matrix V V ℤ} {g : GS V} (hP : GIsSkew P) (hG : g.Holds P) {lam : ℤ}
    {B : List V} (hv : ValidB g lam B) :
    (blockGS g lam B).Holds (gmutateSeq B P) ∧ AbsLe P (gmutateSeq B P) ∧
      ∀ k ∈ B, AbsLe (gmutate k P) (gmutateSeq B P) := by
  obtain ⟨hne, hnd, hl1, hl2, hlv⟩ := hv
  -- reduce to a block starting with any chosen `k ∈ B`
  have key : ∀ k ∈ B, (blockGS g lam B).Holds (gmutateSeq B P) ∧
      AbsLe P (gmutate k P) ∧ AbsLe (gmutate k P) (gmutateSeq B P) := by
    intro k hk
    have hperm : B.Perm (k :: B.erase k) := List.perm_cons_erase hk
    have hseq : gmutateSeq B P = gmutateSeq (B.erase k) (gmutate k P) := by
      rw [gmutateSeq_perm hperm (hG.indep_level lam) hlv, gmutateSeq_cons]
    have hkl : g.ℓ k = lam := hlv k hk
    have hnde : (B.erase k).Nodup := hnd.erase k
    have hke : k ∉ B.erase k := hnd.not_mem_erase
    have hmem : ∀ z, z ∈ B ↔ z = k ∨ z ∈ B.erase k := by
      intro z; rw [hperm.mem_iff]; simp
    rw [hseq]
    by_cases hO : lam < g.υ
    · obtain ⟨hG1, hA1⟩ := hG.gmutate_O hP (by rw [hkl]; exact hl1) (by rw [hkl]; exact hO)
      have hL : ∀ y ∈ B.erase k, (fun x => if x = k then g.μ - 1 else g.ℓ x) y = g.ℓ k := by
        intro y hy
        have : y ≠ k := fun e => hke (e ▸ hy)
        simp [this, hlv y (List.mem_of_mem_erase hy), hkl]
      obtain ⟨hG2, hA2⟩ := GF.U_moves (B.erase k) (hP.gmutate k) hG1 hnde hL
      refine ⟨?_, hA1, hA2⟩
      unfold GS.Holds blockGS
      rw [if_pos hO]
      convert hG2 using 2
      · rename_i z
        by_cases h1 : z = k
        · subst h1; simp [hk]
        · by_cases h2 : z ∈ B.erase k
          · simp [h1, h2, (hmem z).2 (Or.inr h2)]
          · have : z ∉ B := fun h => by rcases (hmem z).1 h with h | h <;> contradiction
            simp [h1, h2, this]
      · exact hkl.symm
    · have hI : g.υ < g.ℓ k := by rw [hkl]; exact lt_of_le_of_ne (not_lt.1 hO) (Ne.symm hl2)
      obtain ⟨hG1, hA1⟩ := hG.gmutate_I hP hI
      have hL : ∀ y ∈ B.erase k,
          (fun x => if x = k then g.μ else if g.ℓ x = g.μ then g.τ + 1 else g.ℓ x) y = g.ℓ k := by
        intro y hy
        have hyk : y ≠ k := fun e => hke (e ▸ hy)
        have hy' := hlv y (List.mem_of_mem_erase hy)
        have hyμ : g.ℓ y ≠ g.μ := by rw [hy']; exact ne_of_gt hl1
        simp only [if_neg hyk, if_neg hyμ]
        exact hy'.trans hkl.symm
      obtain ⟨hG2, hA2⟩ := GF.U_moves (B.erase k) (hP.gmutate k) hG1 hnde hL
      refine ⟨?_, hA1, hA2⟩
      unfold GS.Holds blockGS
      rw [if_neg hO]
      convert hG2 using 2
      · rename_i z
        by_cases h1 : z = k
        · subst h1; simp [hk]
        · by_cases h2 : z ∈ B.erase k
          · simp [h1, h2, (hmem z).2 (Or.inr h2)]
          · have : z ∉ B := fun h => by rcases (hmem z).1 h with h | h <;> contradiction
            simp [h1, h2, this]
      · exact hkl.symm
  obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil B hne
  obtain ⟨h1, h2, h3⟩ := key k hk
  exact ⟨h1, h2.trans h3, fun k' hk' => (key k' hk').2.2⟩

/-! ### Facts on `blockGS` -/

lemma blockGS_υ (g : GS V) (lam : ℤ) (B : List V) : (blockGS g lam B).υ = lam := by
  unfold blockGS; split_ifs <;> rfl

lemma blockGS_mem {g : GS V} {lam : ℤ} {B : List V} {k : V} (hk : k ∈ B) :
    (blockGS g lam B).ℓ k = (blockGS g lam B).μ := by
  unfold blockGS; split_ifs <;> simp [hk]

lemma blockGS_not_mem {g : GS V} {P : Matrix V V ℤ} (hG : g.Holds P) {lam : ℤ} {B : List V}
    {k : V} (hk : k ∉ B) : (blockGS g lam B).μ < (blockGS g lam B).ℓ k := by
  have h1 := hG.lo k
  have h2 := hG.hi k
  unfold blockGS; split_ifs
  · simp [hk]; linarith
  · simp only [hk, if_false]
    split_ifs with h
    · linarith
    · exact lt_of_le_of_ne h1 (Ne.symm h)

lemma blockGS_eq_υ {g : GS V} {P : Matrix V V ℤ} (hG : g.Holds P) {lam : ℤ} {B : List V}
    (hv : ValidB g lam B) {k : V} (hk : k ∉ B) :
    (blockGS g lam B).ℓ k = lam ↔ g.ℓ k = lam := by
  obtain ⟨hne, _, hl1, _, hlv⟩ := hv
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil B hne
  have hlt : lam ≤ g.τ := by rw [← hlv x hx]; exact hG.hi x
  unfold blockGS; split_ifs
  · simp [hk]
  · simp only [hk, if_false]
    split_ifs with h
    · constructor <;> intro h' <;> linarith
    · rfl

/-! ### Lists of blocks -/

/-- The letters of a list of blocks. -/
def flat (bs : List (ℤ × List V)) : List V := bs.flatMap Prod.snd

/-- The growth data after a list of blocks. -/
def gsAfter (g : GS V) : List (ℤ × List V) → GS V
  | [] => g
  | b :: r => gsAfter (blockGS g b.1 b.2) r

/-- A valid list of blocks. -/
def ValidL (g : GS V) : List (ℤ × List V) → Prop
  | [] => True
  | b :: r => ValidB g b.1 b.2 ∧ ValidL (blockGS g b.1 b.2) r

lemma flat_append (bs cs : List (ℤ × List V)) : flat (bs ++ cs) = flat bs ++ flat cs := by
  simp [flat]

lemma flat_singleton (b : ℤ × List V) : flat [b] = b.2 := by simp [flat]

lemma gsAfter_append (g : GS V) (pre : List (ℤ × List V)) (b : ℤ × List V) :
    gsAfter g (pre ++ [b]) = blockGS (gsAfter g pre) b.1 b.2 := by
  induction pre generalizing g with
  | nil => rfl
  | cons c pre ih => exact ih _

lemma validL_append (g : GS V) (pre : List (ℤ × List V)) (b : ℤ × List V) :
    ValidL g (pre ++ [b]) ↔ ValidL g pre ∧ ValidB (gsAfter g pre) b.1 b.2 := by
  induction pre generalizing g with
  | nil => simp [ValidL, gsAfter]
  | cons c pre ih =>
    simp only [List.cons_append, ValidL, gsAfter]
    rw [ih]; tauto

/-- A valid list of blocks keeps the growth form and enlarges absolute entries. -/
theorem rep_GF :
    ∀ (bs : List (ℤ × List V)) {g : GS V} {P : Matrix V V ℤ}, GIsSkew P → g.Holds P → ValidL g bs →
      (gsAfter g bs).Holds (gmutateSeq (flat bs) P) ∧ AbsLe P (gmutateSeq (flat bs) P)
  | [], _, P, _, hG, _ => ⟨hG, AbsLe.refl P⟩
  | b :: r, g, P, hP, hG, hv => by
    obtain ⟨h1, h2, _⟩ := block_lemma hP hG hv.1
    have := rep_GF r (g := blockGS g b.1 b.2) (hP.gmutateSeq b.2) h1 hv.2
    simp only [flat, List.flatMap_cons, gmutateSeq_append] at this ⊢
    exact ⟨this.1, h2.trans this.2⟩

/-! ### Full matrices with frozen rows -/

section Full

variable {D : Type*} [DecidableEq D]

/-- The principal block. -/
def princ (M : Matrix (V ⊕ D) (V ⊕ D) ℤ) : Matrix V V ℤ := M.submatrix Sum.inl Sum.inl

/-- Mutating along a word of principal letters. -/
def run (s : Matrix (V ⊕ D) (V ⊕ D) ℤ) (l : List V) : Matrix (V ⊕ D) (V ⊕ D) ℤ :=
  gmutateSeq (l.map Sum.inl) s

lemma princ_gmutate (k : V) (M : Matrix (V ⊕ D) (V ⊕ D) ℤ) :
    princ (gmutate (Sum.inl k) M) = gmutate k (princ M) :=
  gmutate_submatrix (Function.Embedding.inl : V ↪ V ⊕ D) M k

lemma princ_run (s : Matrix (V ⊕ D) (V ⊕ D) ℤ) (l : List V) :
    princ (run s l) = gmutateSeq l (princ s) := by
  induction l generalizing s with
  | nil => rfl
  | cons k l ih =>
    simp only [run, List.map_cons, gmutateSeq_cons] at ih ⊢
    rw [ih, princ_gmutate]

lemma run_append (s : Matrix (V ⊕ D) (V ⊕ D) ℤ) (l l' : List V) :
    run s (l ++ l') = run (run s l) l' := by
  simp [run, gmutateSeq_append]

lemma run_cons (s : Matrix (V ⊕ D) (V ⊕ D) ℤ) (k : V) (l : List V) :
    run s (k :: l) = run (gmutate (Sum.inl k) s) l := rfl

lemma princ_smul (ε : ℤ) (M : Matrix (V ⊕ D) (V ⊕ D) ℤ) : princ (ε • M) = ε • princ M := rfl

/-- Same-level principal vertices are nonadjacent in the full matrix. -/
lemma indep_full {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {t : Matrix (V ⊕ D) (V ⊕ D) ℤ} {g : GS V}
    (hG : g.Holds (ε • princ t)) (lam : ℤ) :
    Indep (fun z => ∃ x, z = Sum.inl x ∧ g.ℓ x = lam) t := by
  rintro _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
  have := hG.same x y (hx.trans hy.symm)
  rcases hε with rfl | rfl <;> simpa [princ] using this

/-- Removing a letter from the last block (Tang: "commute its occurrence in the last block to the end and
cancel the two equal letters"). -/
lemma run_block_erase {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {t : Matrix (V ⊕ D) (V ⊕ D) ℤ} {g : GS V}
    (hG : g.Holds (ε • princ t)) {lam : ℤ} {B : List V} (hlv : ∀ x ∈ B, g.ℓ x = lam) {k : V}
    (hk : k ∈ B) : gmutate (Sum.inl k) (run t B) = run t (B.erase k) := by
  have hperm : B.Perm (B.erase k ++ [k]) := (List.perm_cons_erase hk).trans (List.perm_append_singleton _ _).symm
  have h1 : run t B = run t (B.erase k ++ [k]) := by
    unfold run
    refine gmutateSeq_perm (hperm.map _) (indep_full hε hG lam) ?_
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    exact ⟨x, rfl, hlv x hx⟩
  rw [h1, run_append]
  simp [run]

/-- `bs` starts with a block of level `lam₀`. -/
def HeadLev (lam₀ : ℤ) (bs : List (ℤ × List V)) : Prop := ∃ B r, bs = (lam₀, B) :: r

lemma headLev_snoc {lam₀ : ℤ} {pre : List (ℤ × List V)} {b : ℤ × List V}
    (h : HeadLev lam₀ (pre ++ [b])) :
    (pre ≠ [] → HeadLev lam₀ pre ∧ ∀ cs, HeadLev lam₀ (pre ++ cs)) ∧ (pre = [] → b.1 = lam₀) := by
  obtain ⟨B, r, he⟩ := h
  constructor
  · intro hne
    obtain ⟨c, pre', rfl⟩ := List.exists_cons_of_ne_nil hne
    simp only [List.cons_append, List.cons.injEq] at he
    exact ⟨⟨B, pre', by rw [he.1]⟩, fun cs => ⟨B, pre' ++ cs, by rw [he.1]; simp⟩⟩
  · rintro rfl
    simp only [List.nil_append, List.cons.injEq] at he
    rw [he.1]

/-- **Excursion lemma** (Tang §9). -/
theorem excursion {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (Big : Matrix V V ℤ → Prop)
    (hBig : ∀ P P', AbsLe P P' → Big P → Big P') {s : Matrix (V ⊕ D) (V ⊕ D) ℤ} (hs : GIsSkew s)
    {g : GS V} (hG : g.Holds (ε • princ s)) {k₀ : V} (hk₀1 : g.μ < g.ℓ k₀) (hk₀2 : g.ℓ k₀ ≠ g.υ)
    (hB : Big (princ s) ∨ ∀ k, g.ℓ k = g.ℓ k₀ → Big (princ (gmutate (Sum.inl k) s)))
    (w : List V) (hend : ¬ Big (princ (run s (k₀ :: w)))) :
    ∃ n, 1 ≤ n ∧ n ≤ (k₀ :: w).length ∧ run s ((k₀ :: w).take n) = s := by
  set L := k₀ :: w with hL
  set lam₀ := g.ℓ k₀ with hlam₀
  have hεP : ∀ (l : List V) (t : Matrix (V ⊕ D) (V ⊕ D) ℤ),
      gmutateSeq l (ε • princ t) = ε • princ (run t l) := by
    intro l t; rw [gmutateSeq_smul_sign hε, princ_run]
  have hskew : ∀ l, GIsSkew (ε • princ (run s l)) := by
    intro l
    have h1 : GIsSkew (princ (run s l)) := fun x y => (hs.gmutateSeq (l.map Sum.inl)) _ _
    rcases hε with rfl | rfl
    · simpa using h1
    · intro x y; simp [h1 x y]
  have hskew0 : GIsSkew (ε • princ s) := by simpa [run] using hskew []
  -- growth data along a representation
  have hrep : ∀ bs, ValidL g bs → (gsAfter g bs).Holds (ε • princ (run s (flat bs))) ∧
      AbsLe (ε • princ s) (ε • princ (run s (flat bs))) := by
    intro bs hv
    have := rep_GF bs hskew0 hG hv
    rwa [hεP] at this
  -- every represented state is `Big`
  have hbig : ∀ bs, ValidL g bs → HeadLev lam₀ bs → Big (princ (run s (flat bs))) := by
    rintro bs hv ⟨B₁, r, rfl⟩
    obtain ⟨hv1, hvr⟩ := hv
    obtain ⟨h1, h2, h3⟩ := block_lemma hskew0 hG hv1
    rw [hεP] at h1 h2 h3
    have hr := rep_GF r (hskew B₁) h1 hvr
    rw [hεP, ← run_append] at hr
    have hflat : flat ((lam₀, B₁) :: r) = B₁ ++ flat r := by simp [flat]
    rw [hflat]
    have hA : AbsLe (princ (run s B₁)) (princ (run s (B₁ ++ flat r))) := (AbsLe.smul hε).1 hr.2
    rcases hB with hB | hB
    · exact hBig _ _ hA (hBig _ _ ((AbsLe.smul hε).1 h2) hB)
    · obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil B₁ hv1.1
      have hk' := h3 k hk
      rw [show gmutate k (ε • princ s) = ε • princ (gmutate (Sum.inl k) s) by
        rw [princ_gmutate]; rcases hε with rfl | rfl <;> simp [gmutate_neg]] at hk'
      exact hBig _ _ hA (hBig _ _ ((AbsLe.smul hε).1 hk') (hB k (hv1.2.2.2.2 k hk)))
  -- the invariant along prefixes
  have main : ∀ n, 1 ≤ n → n ≤ L.length →
      (∃ n', 1 ≤ n' ∧ n' ≤ n ∧ run s (L.take n') = s) ∨
      (∃ bs, ValidL g bs ∧ HeadLev lam₀ bs ∧ run s (L.take n) = run s (flat bs)) := by
    intro n hn1 hn2
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hnpos
      · right
        refine ⟨[(lam₀, [k₀])], ⟨⟨by simp, by simp, hk₀1, hk₀2, by simp [hlam₀]⟩, trivial⟩,
          ⟨[k₀], [], rfl⟩, ?_⟩
        simp [L, flat]
      rcases ih hnpos (by omega) with h | ⟨bs, hv, hh, hrun⟩
      · obtain ⟨n', h1, h2, h3⟩ := h
        exact Or.inl ⟨n', h1, by omega, h3⟩
      have htake : L.take (n + 1) = L.take n ++ [L[n]'(by omega)] := by
        rw [List.take_succ, List.getElem?_eq_getElem (by omega)]; rfl
      set k := L[n]'(by omega) with hk
      have hstep : run s (L.take (n + 1)) = gmutate (Sum.inl k) (run s (flat bs)) := by
        rw [htake, run_append, hrun]; rfl
      have hne : bs ≠ [] := by rintro rfl; obtain ⟨_, _, h⟩ := hh; cases h
      have hdec := List.dropLast_append_getLast hne
      set pre := bs.dropLast
      set b := bs.getLast hne
      rw [← hdec] at hv hh hstep
      obtain ⟨hvpre, hvb⟩ := (validL_append g pre b).1 hv
      have hgp := (hrep pre hvpre).1
      set gp := gsAfter g pre
      obtain ⟨hbne, hbnd, hbl1, hbl2, hblv⟩ := hvb
      have hflatb : run s (flat (pre ++ [b])) = run (run s (flat pre)) b.2 := by
        rw [flat_append, flat_singleton, run_append]
      by_cases hkB : k ∈ b.2
      · have hcanc := run_block_erase hε hgp hblv hkB
        by_cases he : b.2.erase k = []
        · rw [he] at hcanc
          by_cases hpre : pre = []
          · left
            refine ⟨n + 1, by omega, le_rfl, ?_⟩
            rw [hstep, hflatb, hcanc, hpre]; rfl
          · right
            refine ⟨pre, hvpre, ((headLev_snoc hh).1 hpre).1, ?_⟩
            rw [hstep, hflatb, hcanc]; rfl
        · right
          refine ⟨pre ++ [(b.1, b.2.erase k)], ?_, ?_, ?_⟩
          · rw [validL_append]
            exact ⟨hvpre, he, hbnd.erase k, hbl1, hbl2,
              fun x hx => hblv x (List.mem_of_mem_erase hx)⟩
          · by_cases hpre : pre = []
            · rw [hpre, (headLev_snoc hh).2 hpre]; exact ⟨_, [], rfl⟩
            · exact ((headLev_snoc hh).1 hpre).2 _
          · rw [hstep, hflatb, hcanc, flat_append, flat_singleton, run_append]
      · by_cases hlev : gp.ℓ k = b.1
        · right
          refine ⟨pre ++ [(b.1, b.2 ++ [k])], ?_, ?_, ?_⟩
          · rw [validL_append]
            refine ⟨hvpre, by simp, ?_, hbl1, hbl2, ?_⟩
            · refine List.nodup_append.2 ⟨hbnd, List.nodup_singleton k, ?_⟩
              intro a ha c hc
              rw [List.mem_singleton] at hc
              rw [hc]; rintro rfl; exact hkB ha
            · intro x hx
              rcases List.mem_append.1 hx with hx | hx
              · exact hblv x hx
              · rw [List.mem_singleton.1 hx]; exact hlev
          · by_cases hpre : pre = []
            · rw [hpre, (headLev_snoc hh).2 hpre]; exact ⟨_, [], rfl⟩
            · exact ((headLev_snoc hh).1 hpre).2 _
          · rw [hstep, hflatb, flat_append, flat_singleton, run_append, run_append]; rfl
        · right
          set g' := blockGS gp b.1 b.2
          refine ⟨pre ++ [b] ++ [(g'.ℓ k, [k])], ?_, ?_, ?_⟩
          · rw [validL_append, gsAfter_append]
            refine ⟨hv, by simp, by simp, blockGS_not_mem hgp hkB, ?_, ?_⟩
            swap
            · intro x hx; rw [List.mem_singleton.1 hx]
            rw [blockGS_υ]
            intro h
            exact hlev ((blockGS_eq_υ hgp ⟨hbne, hbnd, hbl1, hbl2, hblv⟩ hkB).1 h)
          · obtain ⟨B, r, he⟩ := hh
            exact ⟨B, r ++ [(g'.ℓ k, [k])], by rw [he]; simp⟩
          · rw [hstep, flat_append (pre ++ [b]), flat_singleton, run_append]; rfl
  rcases main L.length (by simp [L]) le_rfl with h | ⟨bs, hv, hh, hrun⟩
  · obtain ⟨n', h1, h2, h3⟩ := h
    exact ⟨n', h1, h2, h3⟩
  · exfalso
    apply hend
    rw [← List.take_length (l := L), hrun]
    exact hbig bs hv hh

end Full

end TangNP
