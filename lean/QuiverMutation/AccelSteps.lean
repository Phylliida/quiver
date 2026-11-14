import QuiverMutation.AccelRun

/-!
# Every run of ACCEL-R terminates (writeup §8.7, proof of Theorem `accelr`)

A small-step semantics of ACCEL-R covering all of its choices: which thick move, which top on
ties, and any allowed firing in a reduction, stopped at any T-position. A configuration is a state
and a call stack. `AStep` has one step per thick move, episode start, return, single firing, and
end of a reduction. Macro-firings are nonempty compositions of firings (`macro_steps`).

* `acc_of_good`, `no_infinite_run`: there is no infinite run.
* `progress`, `halts_at_pi`: a run only stops with an empty stack, at `Π_φ`.

The ranking is `(meas Γ, V)` in lexicographic order; firings and thick steps lower `meas`, the other
steps lower `V`. An episode cannot end at the state where it started (`no_fresh_finish`, by (F2)
and the choice of the top).
-/

namespace QuiverMutation

open Matrix Kac

variable {n : ℕ}

namespace Accel

section Defs

variable (B : Mat n) (φ : Fin n → ℝ)

/-- Frames: `loop I` is the call `ACCEL-R(I)` at the head of its loop; `red I y Γ₀` is the call on
`I` in an episode with top `y` started at `Γ₀` (ghost data, used only in proofs). -/
inductive Frame
  | loop (I : Finset (Fin n))
  | red (I : Finset (Fin n)) (y : Fin n) (Γ0 : St B φ)

/-- Configurations: a state and a call stack, innermost frame first. -/
abbrev Cfg := St B φ × List (Frame B φ)

/-- One step of ACCEL-R. -/
inductive AStep : Cfg B φ → Cfg B φ → Prop
  | ret {Γ : St B φ} {I : Finset (Fin n)} {rest : List (Frame B φ)} :
      ¬ (sys B φ).pos I Γ → AStep (Γ, .loop I :: rest) (Γ, rest)
  | thick {Γ Γ' : St B φ} {I : Finset (Fin n)} {rest : List (Frame B φ)} :
      (sys B φ).thick I Γ Γ' → AStep (Γ, .loop I :: rest) (Γ', .loop I :: rest)
  | start {Γ : St B φ} {I : Finset (Fin n)} {y : Fin n} {rest : List (Frame B φ)} :
      (sys B φ).pos I Γ → ¬ (sys B φ).hasThick I Γ → (sys B φ).top I Γ y → y ∈ I →
      AStep (Γ, .loop I :: rest) (Γ, .loop (I.erase y) :: .red I y Γ :: rest)
  | fire {Γ Γ' Γ0 : St B φ} {I : Finset (Fin n)} {y : Fin n} {rest : List (Frame B φ)} :
      Fire B φ (I.erase y) y Γ Γ' → AStep (Γ, .red I y Γ0 :: rest) (Γ', .red I y Γ0 :: rest)
  | finish {Γ Γ0 : St B φ} {I : Finset (Fin n)} {y : Fin n} {rest : List (Frame B φ)} :
      TPos B φ (I.erase y) y Γ → AStep (Γ, .red I y Γ0 :: rest) (Γ, .loop I :: rest)

/-- The initial configuration: the top-level call. -/
def init (Γ : St B φ) : Cfg B φ := (Γ, [.loop Finset.univ])

end Defs

section Inv

variable {B : Mat n} {φ : Fin n → ℝ}

/-- The index set of a frame. -/
def Frame.set : Frame B φ → Finset (Fin n)
  | .loop I => I
  | .red I _ _ => I

/-- The facts recorded at the start of an episode. -/
def Frame.Ok : Frame B φ → Prop
  | .loop _ => True
  | .red I y Γ0 => (sys B φ).pos I Γ0 ∧ ¬ (sys B φ).hasThick I Γ0 ∧ (sys B φ).top I Γ0 y ∧ y ∈ I

/-- Well-formed stacks: each frame below the head is an episode whose sub-call is the frame above
it; the bottom frame is a call on all indices. -/
def Chain : List (Frame B φ) → Prop
  | [] => True
  | [f] => f.Ok ∧ f.set = Finset.univ
  | f :: g :: rest => f.Ok ∧ (∃ I y Γ0, g = .red I y Γ0 ∧ f.set = I.erase y) ∧ Chain (g :: rest)

/-- A reducing head frame has returned from its sub-call. -/
def HeadRed (Γ : St B φ) : List (Frame B φ) → Prop
  | .red I y _ :: _ => ¬ (sys B φ).pos (I.erase y) Γ
  | _ => True

/-- The invariant of reachable configurations. -/
structure Good (H0 : ℝ) (c : Cfg B φ) : Prop where
  hH : ∀ i, ev φ (c.1.1 i) ≤ H0
  chain : Chain c.2
  head : HeadRed c.1 c.2
  fin : c.2 = [] → ¬ (sys B φ).pos Finset.univ c.1

open Classical in
/-- Weights of frames. -/
noncomputable def wt (Γ : St B φ) : Frame B φ → ℕ
  | .loop I => I.card + 1
  | .red I _ Γ0 => if Γ0 = Γ then 0 else I.card + 2

/-- The stack part of the ranking. -/
noncomputable def V (c : Cfg B φ) : ℕ := (c.2.map (wt c.1)).sum

lemma chain_swap {f g : Frame B φ} {rest : List (Frame B φ)} (h : Chain (f :: rest)) (hg : g.Ok)
    (hs : g.set = f.set) : Chain (g :: rest) := by
  cases rest with
  | nil => exact ⟨hg, hs ▸ h.2⟩
  | cons k rest => exact ⟨hg, hs ▸ h.2.1, h.2.2⟩

lemma pos_congr {S : Finset (Fin n)} {Γ Γ' : St B φ} (h : ∀ k ∈ S, Γ'.1 k = Γ.1 k) :
    (sys B φ).pos S Γ' ↔ (sys B φ).pos S Γ := by
  constructor
  · rintro ⟨i, hi, j, hj, hij, hp⟩; exact ⟨i, hi, j, hj, hij, by rwa [h i hi, h j hj] at hp⟩
  · rintro ⟨i, hi, j, hj, hij, hp⟩; exact ⟨i, hi, j, hj, hij, by rwa [h i hi, h j hj]⟩

end Inv

section Term

variable {B : Mat n} (hB : IsSkew B) {φ : Fin n → ℝ} (hgen : Generic B φ) {w0 : Mat n}
  (hw0 : IsW (cartan B) w0) (hP : PosSys B φ = WPos B w0) {hmin : ℝ} (hm : 0 < hmin)
  (hmle : ∀ β ∈ PosSys B φ, hmin ≤ ev φ β) (H0 : ℝ)
  (hF : {v | v ∈ PosSys B φ ∧ ev φ v ≤ H0}.Finite)

/-- The ranking. -/
noncomputable def rank (c : Cfg B φ) : ℕ ×ₗ ℕ := toLex (meas H0 hF c.1, V c)

include hB hgen hw0 hP in
/-- A thick step never raises a height and lowers one. -/
lemma thick_le {I : Finset (Fin n)} {Γ Γ' : St B φ} (h : (sys B φ).thick I Γ Γ') :
    (∀ k, ev φ (Γ'.1 k) ≤ ev φ (Γ.1 k)) ∧ ∃ j, ev φ (Γ'.1 j) < ev φ (Γ.1 j) := by
  obtain ⟨i, -, j, -, ⟨hij, hα, hlt⟩, ht, he⟩ := h
  have hS := isCartanLike_cartan hB
  have hne : Γ.1 i ≠ Γ.1 j := ne_of_unimod Γ.2.unimod hij
  have hα' : 0 < bil (cartan B) (Γ.1 j) (Γ.1 i) := by rw [bil_comm hS]; exact hα
  obtain ⟨m1, m2⟩ := macro_le hB hgen hw0 hP (Γ.2.pos i) (Γ.2.pos j) hne hα' hlt
  have hi1 : Γ'.1 i = (macroNew B φ (Γ.1 i) (Γ.1 j)).1 := by
    rw [he, Function.update_of_ne hij, Function.update_self]
  have hj1 : Γ'.1 j = (macroNew B φ (Γ.1 i) (Γ.1 j)).2 := by
    rw [he, Function.update_self]
  have hk1 : ∀ k, k ≠ i → k ≠ j → Γ'.1 k = Γ.1 k := fun k hki hkj => by
    rw [he, Function.update_of_ne hkj, Function.update_of_ne hki]
  have hle1 : ∀ k, ev φ (Γ'.1 k) ≤ ev φ (Γ.1 k) := fun k => by
    by_cases hkj : k = j
    · subst hkj; rw [hj1]; exact m2
    by_cases hki : k = i
    · subst hki; rw [hi1]; exact m1
    rw [hk1 k hki hkj]
  refine ⟨hle1, ?_⟩
  by_cases hs : ev φ (Γ'.1 j) < ev φ (Γ.1 j)
  · exact ⟨j, hs⟩
  · refine ⟨i, ?_⟩
    by_contra hc
    have e1 : ev φ (Γ'.1 i) = ev φ (Γ.1 i) := le_antisymm (hle1 i) (not_lt.1 hc)
    have e2 : ev φ (Γ'.1 j) = ev φ (Γ.1 j) := le_antisymm (hle1 j) (not_lt.1 hs)
    unfold IsThick at ht
    rw [← hi1, ← hj1, e1, e2] at ht
    have := mul_pos (Γ.2.pos i).2 (Γ.2.pos j).2
    linarith

include hB hgen hw0 hP in
/-- **An episode cannot end where it started**: if the sub-call returns without change and the
state is a T-position, (F2) and the choice of the top give a thick move. -/
lemma no_fresh_finish {I : Finset (Fin n)} {y : Fin n} {Γ : St B φ}
    (hpos : (sys B φ).pos I Γ) (hth : ¬ (sys B φ).hasThick I Γ) (htop : (sys B φ).top I Γ y)
    (hy : y ∈ I) (hS0 : ¬ (sys B φ).pos (I.erase y) Γ) (hT : TPos B φ (I.erase y) y Γ) :
    False := by
  have hS := isCartanLike_cartan hB
  obtain ⟨σ0, hσ0, hp0⟩ : ∃ σ ∈ I.erase y, 0 < bil (cartan B) (Γ.1 y) (Γ.1 σ) := by
    obtain ⟨i, hi, j, hj, hij, hp⟩ := hpos
    by_cases hiy : i = y
    · subst hiy; exact ⟨j, Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩, hp⟩
    by_cases hjy : j = y
    · subst hjy; exact ⟨i, Finset.mem_erase.2 ⟨hiy, hi⟩, by rw [bil_comm hS]; exact hp⟩
    exact absurd ⟨i, Finset.mem_erase.2 ⟨hiy, hi⟩, j, Finset.mem_erase.2 ⟨hjy, hj⟩, hij, hp⟩ hS0
  rcases hT with hall | ⟨σ, hσ, hpσ, hge⟩
  · exact absurd (hall σ0 hσ0) (not_le.2 hp0)
  have hσy : σ ≠ y := (Finset.mem_erase.1 hσ).1
  have hσI : σ ∈ I := (Finset.mem_erase.1 hσ).2
  have hz := Γ.2.pos σ
  have hx := Γ.2.pos y
  have hxz : Γ.1 y ≠ Γ.1 σ := ne_of_unimod Γ.2.unimod (Ne.symm hσy)
  have hne := heights_ne hB hw0 hP hgen hz hx (Ne.symm hxz) hpσ
  have hsl : ev φ (Γ.1 σ) < ev φ (Γ.1 y) := lt_of_le_of_ne (htop σ hσI) hne
  have hroot : IsRealRoot (cartan B) (Γ.1 y - bil (cartan B) (Γ.1 y) (Γ.1 σ) • Γ.1 σ) := by
    have := (hz.1.reflMat_isW hS).isRealRoot hx.1
    rwa [reflMat_mulVec, bil_comm hS] at this
  have hev : ev φ (Γ.1 y - bil (cartan B) (Γ.1 y) (Γ.1 σ) • Γ.1 σ) =
      ev φ (Γ.1 y) - bil (cartan B) (Γ.1 y) (Γ.1 σ) * ev φ (Γ.1 σ) := by
    simp only [sub_eq_add_neg, ev_add, ev_neg, ev_smul]
  have hneg : ev φ (Γ.1 y) - bil (cartan B) (Γ.1 y) (Γ.1 σ) * ev φ (Γ.1 σ) < 0 := by
    have h0 := hgen _ hroot
    rw [hev] at h0
    exact lt_of_le_of_ne (by linarith) h0
  have hp' : 0 < bil (cartan B) (Γ.1 σ) (Γ.1 y) := by rw [bil_comm hS]; exact hpσ
  exact hth ⟨σ, hσI, y, hy, ⟨hσy, hp', hsl⟩,
    thick_of_case2 hB hgen hw0 hP hz hx (Ne.symm hxz) hpσ hsl hneg⟩

include hB hgen hw0 hP in
/-- Steps preserve the invariant. -/
theorem good_step {c c' : Cfg B φ} (hc : Good H0 c) (hs : AStep B φ c c') : Good H0 c' := by
  cases hs with
  | @ret Γ I rest hp =>
    obtain ⟨hH, hch, -, -⟩ := hc
    cases rest with
    | nil => exact ⟨hH, trivial, trivial, fun _ => by have := hch.2; simp only [Frame.set] at this; rwa [← this]⟩
    | cons g rest =>
      obtain ⟨-, ⟨I', y, Γ0, rfl, hI⟩, hch'⟩ := hch
      simp only [Frame.set] at hI
      exact ⟨hH, hch', show ¬ (sys B φ).pos (I'.erase y) Γ from hI ▸ hp, fun h => by simp at h⟩
  | @thick Γ Γ' I rest ht =>
    obtain ⟨hH, hch, -, -⟩ := hc
    exact ⟨fun k => ((thick_le hB hgen hw0 hP ht).1 k).trans (hH k), hch, trivial,
      fun h => by simp at h⟩
  | @start Γ I y rest hp hth htop hy =>
    obtain ⟨hH, hch, -, -⟩ := hc
    refine ⟨hH, ⟨trivial, ⟨I, y, Γ, rfl, rfl⟩, chain_swap hch ⟨hp, hth, htop, hy⟩ rfl⟩, trivial,
      fun h => by simp at h⟩
  | @fire Γ Γ' Γ0 I y rest hf =>
    obtain ⟨hH, hch, hhd, -⟩ := hc
    obtain ⟨f1, f2⟩ := fire_frame hf
    refine ⟨fun k => ?_, hch, ?_, fun h => by simp at h⟩
    · by_cases hk : k = y
      · subst hk; exact f2.trans (hH k)
      · rw [f1 k hk]; exact hH k
    · show ¬ (sys B φ).pos (I.erase y) Γ'
      rw [pos_congr fun k hk => f1 k (Finset.ne_of_mem_erase hk)]
      exact hhd
  | @finish Γ Γ0 I y rest hT =>
    obtain ⟨hH, hch, -, -⟩ := hc
    exact ⟨hH, chain_swap hch trivial rfl, trivial, fun h => by simp at h⟩

include hB hgen hw0 hP hm hmle in
/-- Steps lower the ranking. -/
theorem rank_lt {c c' : Cfg B φ} (hc : Good H0 c) (hs : AStep B φ c c') :
    rank H0 hF c' < rank H0 hF c := by
  unfold rank
  rw [Prod.Lex.toLex_lt_toLex]
  cases hs with
  | @ret Γ I rest hp =>
    right; refine ⟨rfl, ?_⟩
    simp only [V, List.map_cons, List.sum_cons, wt]; omega
  | @thick Γ Γ' I rest ht =>
    left
    obtain ⟨hle, j, hj⟩ := thick_le hB hgen hw0 hP ht
    exact meas_lt H0 hF hle hc.hH hj
  | @start Γ I y rest hp hth htop hy =>
    right; refine ⟨rfl, ?_⟩
    have := Finset.card_erase_of_mem hy
    have h1 : 1 ≤ I.card := Finset.card_pos.2 ⟨y, hy⟩
    simp only [V, List.map_cons, List.sum_cons, wt, ↓reduceIte]; omega
  | @fire Γ Γ' Γ0 I y rest hf =>
    left
    obtain ⟨f1, f2⟩ := fire_frame hf
    have hd := fire_drop hmle hf
    refine meas_lt H0 hF (fun k => ?_) hc.hH (j := y) (by linarith)
    by_cases hk : k = y
    · subst hk; exact f2
    · rw [f1 k hk]
  | @finish Γ Γ0 I y rest hT =>
    right; refine ⟨rfl, ?_⟩
    by_cases h0 : Γ0 = Γ
    · exfalso
      subst h0
      obtain ⟨-, hch, hhd, -⟩ := hc
      have hok : (Frame.red I y Γ0 : Frame B φ).Ok := by
        cases rest with
        | nil => exact hch.1
        | cons _ _ => exact hch.1
      obtain ⟨hp, hth, htop, hy⟩ := hok
      exact no_fresh_finish hB hgen hw0 hP hp hth htop hy hhd hT
    · simp only [V, List.map_cons, List.sum_cons, wt, if_neg h0]; omega

include hB hgen hw0 hP hm hmle hF in
/-- **Every run of ACCEL-R terminates**: every good configuration is accessible for the converse
of the step relation. -/
theorem acc_of_good : ∀ c : Cfg B φ, Good H0 c → Acc (fun a b => AStep B φ b a) c := by
  suffices h : ∀ r : ℕ ×ₗ ℕ, ∀ c : Cfg B φ, rank H0 hF c = r → Good H0 c →
      Acc (fun a b => AStep B φ b a) c from fun c hc => h _ c rfl hc
  intro r
  induction r using (wellFounded_lt (α := ℕ ×ₗ ℕ)).induction with
  | _ r ih =>
  intro c hr hc
  exact Acc.intro c fun c' hs =>
    ih _ (hr ▸ rank_lt hB hgen hw0 hP hm hmle H0 hF hc hs) c' rfl
      (good_step hB hgen hw0 hP H0 hc hs)

omit hB hgen hw0 hP hm hmle hF in
lemma good_init (Γ : St B φ) (hH : ∀ i, ev φ (Γ.1 i) ≤ H0) : Good H0 (init B φ Γ) :=
  ⟨hH, ⟨trivial, rfl⟩, trivial, fun h => by simp [init] at h⟩

lemma not_infinite {α : Type*} {R : α → α → Prop} {a : α} (h : Acc (fun x y => R y x) a) :
    ¬ ∃ f : ℕ → α, f 0 = a ∧ ∀ k, R (f k) (f (k + 1)) := by
  induction h with
  | intro a _ ih =>
    rintro ⟨f, h0, hf⟩
    exact ih (f 1) (h0 ▸ hf 0) ⟨fun k => f (k + 1), rfl, fun k => hf (k + 1)⟩

include hB hgen hw0 hP hm hmle in
/-- **No infinite run** of ACCEL-R starts from a valid state with heights `≤ H₀`. -/
theorem no_infinite_run (Γ : St B φ) (hH : ∀ i, ev φ (Γ.1 i) ≤ H0) :
    ¬ ∃ f : ℕ → Cfg B φ, f 0 = init B φ Γ ∧ ∀ k, AStep B φ (f k) (f (k + 1)) :=
  not_infinite (acc_of_good hB hgen hw0 hP hm hmle H0 (finite_low hw0 hP H0) _ (good_init H0 Γ hH))

include hB hgen in
/-- A good configuration with a nonempty stack can step. -/
theorem progress {c : Cfg B φ} (hc : Good H0 c) (hne : c.2 ≠ []) : ∃ c', AStep B φ c c' := by
  obtain ⟨Γ, stk⟩ := c
  cases stk with
  | nil => exact absurd rfl hne
  | cons f rest =>
    cases f with
    | loop I =>
      by_cases hpos : (sys B φ).pos I Γ
      swap
      · exact ⟨_, .ret hpos⟩
      by_cases hth : (sys B φ).hasThick I Γ
      · obtain ⟨i, hi, j, hj, hpp, ht⟩ := hth
        exact ⟨(⟨_, macro_valid hB hgen Γ.2 hpp ht⟩, _), .thick ⟨i, hi, j, hj, hpp, ht, rfl⟩⟩
      · have hIne : I.Nonempty := by obtain ⟨i, hi, -⟩ := hpos; exact ⟨i, hi⟩
        obtain ⟨y, hy, htop⟩ := Finset.exists_max_image I (fun k => ev φ (Γ.1 k)) hIne
        exact ⟨_, .start hpos hth htop hy⟩
    | red I y Γ0 =>
      by_cases hT : TPos B φ (I.erase y) y Γ
      · exact ⟨_, .finish hT⟩
      · unfold TPos at hT
        push Not at hT
        obtain ⟨⟨σ, hσ, hp⟩, hall⟩ := hT
        exact ⟨_, .fire (fire_exists hB hgen hσ (Finset.ne_of_mem_erase hσ) hp (hall σ hσ hp))⟩

omit hgen hm hmle hF in
include hB hw0 hP in
/-- A good configuration with an empty stack is at `Π_φ`. -/
theorem good_end {Γ : St B φ} (hc : Good H0 (Γ, [])) :
    ∃ π : Equiv.Perm (Fin n), ∀ i, Γ.1 i = w0 *ᵥ simple (π i) := by
  have hdone := hc.fin rfl
  refine dyer_simple_system hB hw0 Γ.1 (fun i => (Γ.2.pos i).1)
    (fun i => hP ▸ Γ.2.pos i) (fun i j hij => ?_) Γ.2.gen Γ.2.unimod
  by_contra hc; push Not at hc
  exact hdone ⟨i, Finset.mem_univ _, j, Finset.mem_univ _, hij, hc⟩

include hB hgen hw0 hP in
/-- **Every run stops at `Π_φ`**: a configuration reachable from the start where no step applies
has an empty stack and its state is `Π_φ`. -/
theorem halts_at_pi (Γ : St B φ) (hH : ∀ i, ev φ (Γ.1 i) ≤ H0) {c : Cfg B φ}
    (hr : Relation.ReflTransGen (AStep B φ) (init B φ Γ) c) (hstop : ∀ c', ¬ AStep B φ c c') :
    c.2 = [] ∧ ∃ π : Equiv.Perm (Fin n), ∀ i, c.1.1 i = w0 *ᵥ simple (π i) := by
  have hc : Good H0 c := by
    clear hstop
    induction hr with
    | refl => exact good_init H0 Γ hH
    | tail _ hs ih => exact good_step hB hgen hw0 hP H0 ih hs
  have hnil : c.2 = [] := by
    by_contra hne
    obtain ⟨c', hs⟩ := progress hB hgen H0 hc hne
    exact hstop c' hs
  obtain ⟨Γ', stk⟩ := c
  simp only at hnil
  subst hnil
  exact ⟨rfl, good_end hB hw0 hP H0 hc⟩

omit hB hgen hw0 hP hm hmle hF in
/-- Macro-firings are nonempty compositions of firing steps. -/
theorem macro_steps {I : Finset (Fin n)} {y : Fin n} {Γ Γ' Γ0 : St B φ} {rest : List (Frame B φ)}
    (h : MacroR (I.erase y) y Γ Γ') :
    Relation.TransGen (AStep B φ) (Γ, .red I y Γ0 :: rest) (Γ', .red I y Γ0 :: rest) :=
  (macroR_tg h).lift (fun Γ => (Γ, .red I y Γ0 :: rest)) fun _ _ hf => .fire hf

end Term

end Accel

end QuiverMutation
