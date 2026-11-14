import QuiverMutation.AccelRun

/-!
# Every run of ACCEL-R terminates (writeup §8.7, proof of Theorem `accelr`)

A small-step semantics of ACCEL-R covering all of its choices: which thick move, which top on
ties, and any allowed firing in a reduction, stopped at any T-position. A configuration is a state
and a call stack. `AStep` has one step per thick move, episode start, return, single firing, and
end of a reduction. Macro-firings are nonempty compositions of firings (`macro_steps`).

* `acc_of_good`, `no_infinite_run`: there is no infinite run.
* `progress`, `halts_at_pi`: a run only stops with an empty stack, at `Π_φ`.
* `run_call`, `run_count`: every complete run, counted by `Run` (thick steps `τ`, episodes `ε`),
  is a run of the big-step semantics `Call`; so `τ ≤ nX` and `ε ≤ (n - 1)(nX + 1)`.
* `run_steps`: every run, complete or not, has at most
  `nX + n(H₀ - h_min)/h_min + 3(n - 1)(nX + 1) + 1` steps; the middle term bounds the firings
  (polynomial bounds on them need the plays of Conjecture UG).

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

/-! ### Counting the steps of every run -/

section Count

variable (B : Mat n) (φ : Fin n → ℝ)

/-- Runs of ACCEL-R from `a`, with their numbers of thick steps `τ`, episodes `ε`, firings `f`
and steps `N`. -/
inductive Run (a : Cfg B φ) : Cfg B φ → ℕ → ℕ → ℕ → ℕ → Prop
  | refl : Run a a 0 0 0 0
  | ret {Γ : St B φ} {I : Finset (Fin n)} {rest : List (Frame B φ)} {τ ε f N : ℕ} :
      Run a (Γ, .loop I :: rest) τ ε f N → ¬ (sys B φ).pos I Γ → Run a (Γ, rest) τ ε f (N + 1)
  | thick {Γ Γ' : St B φ} {I : Finset (Fin n)} {rest : List (Frame B φ)} {τ ε f N : ℕ} :
      Run a (Γ, .loop I :: rest) τ ε f N → (sys B φ).thick I Γ Γ' →
      Run a (Γ', .loop I :: rest) (τ + 1) ε f (N + 1)
  | start {Γ : St B φ} {I : Finset (Fin n)} {y : Fin n} {rest : List (Frame B φ)} {τ ε f N : ℕ} :
      Run a (Γ, .loop I :: rest) τ ε f N → (sys B φ).pos I Γ → ¬ (sys B φ).hasThick I Γ →
      (sys B φ).top I Γ y → y ∈ I →
      Run a (Γ, .loop (I.erase y) :: .red I y Γ :: rest) τ (ε + 1) f (N + 1)
  | fire {Γ Γ' Γ0 : St B φ} {I : Finset (Fin n)} {y : Fin n} {rest : List (Frame B φ)}
      {τ ε f N : ℕ} :
      Run a (Γ, .red I y Γ0 :: rest) τ ε f N → Fire B φ (I.erase y) y Γ Γ' →
      Run a (Γ', .red I y Γ0 :: rest) τ ε (f + 1) (N + 1)
  | finish {Γ Γ0 : St B φ} {I : Finset (Fin n)} {y : Fin n} {rest : List (Frame B φ)}
      {τ ε f N : ℕ} :
      Run a (Γ, .red I y Γ0 :: rest) τ ε f N → TPos B φ (I.erase y) y Γ →
      Run a (Γ, .loop I :: rest) τ ε f (N + 1)

/-- ACCEL-R with every episode counted as one step (its reduction may be empty). -/
noncomputable def sys1 : Sys (St B φ) (Fin n) where
  pos := (sys B φ).pos
  hasThick := (sys B φ).hasThick
  thick := (sys B φ).thick
  top := (sys B φ).top
  red S y Γ Γ' k := k = 1 ∧ Relation.ReflTransGen (Fire B φ S y) Γ Γ' ∧ TPos B φ S y Γ'

variable {B φ}

/-- A run extends by any step, and its counts of thick steps and episodes do not drop. -/
lemma run_tail {a c c' : Cfg B φ} {τ ε f N : ℕ} (h : Run B φ a c τ ε f N) (hs : AStep B φ c c') :
    ∃ τ' ε' f', Run B φ a c' τ' ε' f' (N + 1) ∧ τ ≤ τ' ∧ ε ≤ ε' := by
  cases hs with
  | ret hp => exact ⟨τ, ε, f, .ret h hp, le_rfl, le_rfl⟩
  | thick ht => exact ⟨τ + 1, ε, f, .thick h ht, by omega, le_rfl⟩
  | start hp hth htop hy => exact ⟨τ, ε + 1, f, .start h hp hth htop hy, le_rfl, by omega⟩
  | fire hf => exact ⟨τ, ε, f + 1, .fire h hf, le_rfl, le_rfl⟩
  | finish hT => exact ⟨τ, ε, f, .finish h hT, le_rfl, le_rfl⟩

/-- `Run` is the reflexive-transitive closure of `AStep`, with counts. -/
theorem run_iff {a c : Cfg B φ} :
    Relation.ReflTransGen (AStep B φ) a c ↔ ∃ τ ε f N, Run B φ a c τ ε f N := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, 0, 0, 0, .refl⟩
    | tail _ hs ih =>
      obtain ⟨τ, ε, f, N, hr⟩ := ih
      obtain ⟨τ', ε', f', hr', -⟩ := run_tail hr hs
      exact ⟨τ', ε', f', N + 1, hr'⟩
  · rintro ⟨τ, ε, f, N, h⟩
    induction h with
    | refl => exact .refl
    | ret _ hp ih => exact ih.tail (.ret hp)
    | thick _ ht ih => exact ih.tail (.thick ht)
    | start _ hp hth htop hy ih => exact ih.tail (.start hp hth htop hy)
    | fire _ hf ih => exact ih.tail (.fire hf)
    | finish _ hT ih => exact ih.tail (.finish hT)

/-- The continuation invariant: what a run from `Γi` that has made `C` steps (thick steps and
episodes), `T` of them thick, owes at the state `Γ` with the stack `stk`. -/
def Inv (Γi : St B φ) : ℕ → ℕ → St B φ → List (Frame B φ) → Prop
  | C, T, Γ, [] => ∃ d s, Call (sys1 B φ) (fun _ => 1) Finset.univ Γi Γ C T d s
  | C, T, Γ, .loop I :: rest => ∀ Γe c t d s, Call (sys1 B φ) (fun _ => 1) I Γ Γe c t d s →
      Inv Γi (C + c) (T + t) Γe rest
  | C, T, Γ, .red I y Γ0 :: rest => ∃ Γ1 c1 t1 d1 s1 C0 T0,
      Call (sys1 B φ) (fun _ => 1) (I.erase y) Γ0 Γ1 c1 t1 d1 s1 ∧
      Relation.ReflTransGen (Fire B φ (I.erase y) y) Γ1 Γ ∧
      (sys B φ).pos I Γ0 ∧ ¬ (sys B φ).hasThick I Γ0 ∧ (sys B φ).top I Γ0 y ∧ y ∈ I ∧
      C = C0 + 1 + c1 ∧ T = T0 + t1 ∧
      ∀ Γe c t d s, Call (sys1 B φ) (fun _ => 1) I Γ0 Γe c t d s → Inv Γi (C0 + c) (T0 + t) Γe rest

lemma inv_run {Γi : St B φ} {c : Cfg B φ} {τ ε f N : ℕ} (h : Run B φ (init B φ Γi) c τ ε f N) :
    Inv Γi (τ + ε) τ c.1 c.2 := by
  induction h with
  | refl =>
    intro Γe c t d s hc
    exact ⟨d, s, by rwa [Nat.zero_add, Nat.zero_add]⟩
  | ret _ hp ih => exact ih _ 0 0 0 false (.done hp)
  | @thick Γ Γ' I rest τ ε f N _ ht ih =>
    intro Γe c t d s hc
    have := ih Γe (c + 1) (t + 1) d false (.thick ht hc)
    rwa [show τ + ε + (c + 1) = τ + 1 + ε + c by omega, show τ + (t + 1) = τ + 1 + t by omega]
      at this
  | @start Γ I y rest τ ε f N _ hp hth htop hy ih =>
    intro Γe c t d s hc
    exact ⟨Γe, c, t, d, s, τ + ε, τ, hc, .refl, hp, hth, htop, hy, by omega, rfl, ih⟩
  | fire _ hf ih =>
    obtain ⟨Γ1, c1, t1, d1, s1, C0, T0, hsub, hrtg, hrest⟩ := ih
    exact ⟨Γ1, c1, t1, d1, s1, C0, T0, hsub, hrtg.tail hf, hrest⟩
  | @finish Γ Γ0 I y rest τ ε f N _ hT ih =>
    obtain ⟨Γ1, c1, t1, d1, s1, C0, T0, hsub, hrtg, hp, hth, htop, hy, hC, hTT, K⟩ := ih
    intro Γe c2 t2 d2 s2 hc
    have hcard : 2 ≤ I.card := by
      obtain ⟨i, hi, j, hj, hij, -⟩ := hp
      exact Finset.one_lt_card.2 ⟨i, hi, j, hj, hij⟩
    have := K Γe _ _ _ _
      (.episode (A := sys1 B φ) hp hth htop hy hcard hsub ⟨rfl, hrtg, hT⟩ le_rfl hc)
    rwa [show C0 + (c1 + 1 + c2) = τ + ε + c2 by omega, show T0 + (t1 + t2) = τ + t2 by omega]
      at this

/-- **Every complete run is a run of the big-step semantics** (`Call`), with every episode
counted as one step: `τ + ε` steps, `τ` of them thick. -/
theorem run_call {Γi Γf : St B φ} {τ ε f N : ℕ} (h : Run B φ (init B φ Γi) (Γf, []) τ ε f N) :
    ∃ d s, Call (sys1 B φ) (fun _ => 1) Finset.univ Γi Γf (τ + ε) τ d s :=
  inv_run h

/-- Runs of `sys1` are runs of ACCEL-R with the same thick steps and episodes. -/
lemma call_conv {I : Finset (Fin n)} {Γ Γ' : St B φ} {c t d : ℕ} {s : Bool}
    (h : Call (sys1 B φ) (fun _ => 1) I Γ Γ' c t d s) :
    ∃ c', Call (sys B φ) (fun _ => 1) I Γ Γ' c' t d s := by
  induction h with
  | done hp => exact ⟨0, .done hp⟩
  | thick ht _ ih => obtain ⟨c', h'⟩ := ih; exact ⟨c' + 1, .thick ht h'⟩
  | @episode I Γ Γ1 Γ2 Γ3 y c1 t1 d1 k c2 t2 d2 s1 s2 hp hth htop hy hcard _ hr _ _ ih1 ih2 =>
    obtain ⟨c1', h1⟩ := ih1
    obtain ⟨c2', h2⟩ := ih2
    obtain ⟨-, hrtg, hT⟩ := hr
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 hrtg with he | htg
    · subst he
      exact ⟨_, .episode hp hth htop hy hcard h1 ⟨.zero _, hT⟩ (Nat.zero_le _) h2⟩
    · exact ⟨_, .episode hp hth htop hy hcard h1 ⟨.succ htg (.zero _), hT⟩ le_rfl h2⟩

/-- The number of episode frames of a stack. -/
def reds : List (Frame B φ) → ℕ
  | [] => 0
  | .loop _ :: rest => reds rest
  | .red _ _ _ :: rest => reds rest + 1

/-- Step accounting: every return pops a frame pushed by an episode (or the top call), and every
end of a reduction closes an episode. -/
lemma run_len {Γi : St B φ} {c : Cfg B φ} {τ ε f N : ℕ} (h : Run B φ (init B φ Γi) c τ ε f N) :
    N + c.2.length + reds c.2 = τ + f + 3 * ε + 1 := by
  induction h with
  | refl => simp [init, reds]
  | ret _ _ ih => simp only [List.length_cons, reds] at ih ⊢; omega
  | thick _ _ ih => simp only [List.length_cons, reds] at ih ⊢; omega
  | start _ _ _ _ _ ih => simp only [List.length_cons, reds] at ih ⊢; omega
  | fire _ _ ih => simp only [List.length_cons, reds] at ih ⊢; omega
  | finish _ _ ih => simp only [List.length_cons, reds] at ih ⊢; omega

variable (hB : IsSkew B) (hgen : Generic B φ) {w0 : Mat n} (hw0 : IsW (cartan B) w0)
  (hP : PosSys B φ = WPos B w0) {hmin : ℝ} (hm : 0 < hmin)
  (hmle : ∀ β ∈ PosSys B φ, hmin ≤ ev φ β) (H0 : ℝ)

include hB hgen hw0 hP hmle in
/-- Every firing lowers the total height by at least `h_min`, and no step raises it. -/
lemma run_fire {Γi : St B φ} {c : Cfg B φ} {τ ε f N : ℕ} (h : Run B φ (init B φ Γi) c τ ε f N) :
    (f : ℝ) * hmin + ∑ i, ev φ (c.1.1 i) ≤ ∑ i, ev φ (Γi.1 i) := by
  induction h with
  | refl => simp [init]
  | ret _ _ ih => exact ih
  | start _ _ _ _ _ ih => exact ih
  | finish _ _ ih => exact ih
  | thick _ ht ih =>
    have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => (thick_le hB hgen hw0 hP ht).1 k
    simp only at ih ⊢; linarith
  | @fire Γ Γ' Γ0 I y rest τ ε f N _ hf ih =>
    have key : ∀ k, ev φ (Γ'.1 k) + (if k = y then hmin else 0) ≤ ev φ (Γ.1 k) := by
      intro k
      by_cases hk : k = y
      · subst hk; simp only [if_true]; linarith [fire_drop hmle hf]
      · simp only [if_neg hk, add_zero]; rw [(fire_frame hf).1 k hk]
    have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => key k
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ y (fun _ => hmin)] at this
    simp only [Finset.mem_univ, if_true] at this ih ⊢
    push_cast; linarith

include hB hgen hw0 hP hm hmle in
/-- **The outer count holds for every run**: a complete run of ACCEL-R from a state with heights
`≤ H₀`, whatever its choices, makes at most `nX` thick steps and at most `(n - 1)(nX + 1)`
episodes, `X = log₂ (H₀/h_min)`. (The firings inside the reductions are not bounded by this.) -/
theorem run_count (Γ : St B φ) (hH : ∀ i, ev φ (Γ.1 i) ≤ H0) {Γf : St B φ} {τ ε f N : ℕ}
    (h : Run B φ (init B φ Γ) (Γf, []) τ ε f N) :
    (τ : ℝ) ≤ n * L hmin H0 ∧ (ε : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * (n * L hmin H0 + 1) := by
  obtain ⟨d, s, h1⟩ := run_call h
  obtain ⟨c', h0⟩ := call_conv h1
  have hp := pot_le (Psi B φ hmin) (fun I Γ Γ1 h => psi_thick hm h)
    (fun S y Γ Γ1 k h => psi_red hm h)
    (fun I Γ y Γ1 Γ2 k c1 t1 d1 s1 htop hy hsub hr hp hnt =>
      consecutive hB hgen hw0 hP hm htop hy hsub hr hp hnt) h0
  have hc := cost_le h1
  have hΨ0 : 0 ≤ Psi B φ hmin Γf :=
    Finset.sum_nonneg fun i _ => L_nonneg hm (hmle _ (Γf.2.pos i))
  have hΨ : Psi B φ hmin Γ ≤ n * L hmin H0 := by
    unfold Psi
    calc ∑ i, L hmin (ev φ (Γ.1 i)) ≤ ∑ _i : Fin n, L hmin H0 :=
          Finset.sum_le_sum fun i _ => L_mono hm (Γ.2.pos i).2 (hH i)
      _ = n * L hmin H0 := by simp
  have husum : usum (fun _ => 1) (Finset.univ : Finset (Fin n)).card = n - 1 := by
    simp [usum]
  rw [husum] at hc
  set e : ℕ := if s then 1 else 0 with he
  have hb : e ≤ 1 := bool_le_one s
  have htd : ((τ + d : ℕ) : ℝ) ≤ n * L hmin H0 := by linarith
  push_cast at htd
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨by linarith, ?_⟩
  have hε : ε ≤ (n - 1) * (τ + d + 1) := by
    have := Nat.mul_le_mul_left (n - 1) (show τ + d + e ≤ τ + d + 1 by omega)
    omega
  have hεR : (ε : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * ((τ : ℝ) + d + 1) := by exact_mod_cast hε
  have hn : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

include hB hgen hw0 hP in
/-- Runs from the start pass through good configurations. -/
lemma run_good {Γ : St B φ} (hH : ∀ i, ev φ (Γ.1 i) ≤ H0) {c : Cfg B φ} {τ ε f N : ℕ}
    (h : Run B φ (init B φ Γ) c τ ε f N) : Good H0 c := by
  have hr := run_iff.2 ⟨τ, ε, f, N, h⟩
  clear h
  induction hr with
  | refl => exact good_init H0 Γ hH
  | tail _ hs ih => exact good_step hB hgen hw0 hP H0 ih hs

include hB hgen hw0 hP in
/-- Every run extends to a complete run (by termination and progress). -/
lemma run_extend {a : Cfg B φ} : ∀ c : Cfg B φ, Acc (fun x y => AStep B φ y x) c → Good H0 c →
    ∀ {τ ε f N : ℕ}, Run B φ a c τ ε f N →
      ∃ Γf τ' ε' f' N', Run B φ a (Γf, []) τ' ε' f' N' ∧ τ ≤ τ' ∧ ε ≤ ε' := by
  intro c hacc
  induction hacc with
  | intro c _ ih =>
    intro hc τ ε f N hr
    by_cases hne : c.2 = []
    · obtain ⟨Γ, stk⟩ := c
      simp only at hne
      subst hne
      exact ⟨Γ, τ, ε, f, N, hr, le_rfl, le_rfl⟩
    · obtain ⟨c', hs⟩ := progress hB hgen H0 hc hne
      obtain ⟨τ1, ε1, f1, hr', h1, h2⟩ := run_tail hr hs
      obtain ⟨Γf, τ', ε', f', N', hf, h3, h4⟩ :=
        ih c' hs (good_step hB hgen hw0 hP H0 hc hs) hr'
      exact ⟨Γf, τ', ε', f', N', hf, h1.trans h3, h2.trans h4⟩

include hB hgen hw0 hP hm hmle in
/-- **A finite bound on the number of steps of every run** of ACCEL-R from a state with heights
`≤ H₀`, whatever its choices: at most `nX + n(H₀ - h_min)/h_min + 3(n - 1)(nX + 1) + 1` steps,
`X = log₂ (H₀/h_min)`. The middle term bounds the firings (`run_fire`: each lowers the total
height by `h_min`) and is exponential in `X`. -/
theorem run_steps (Γ : St B φ) (hH : ∀ i, ev φ (Γ.1 i) ≤ H0) {c : Cfg B φ} {τ ε f N : ℕ}
    (h : Run B φ (init B φ Γ) c τ ε f N) :
    (N : ℝ) ≤ n * L hmin H0 + n * (H0 - hmin) / hmin +
      3 * (((n - 1 : ℕ) : ℝ) * (n * L hmin H0 + 1)) + 1 := by
  have hc := run_good hB hgen hw0 hP H0 hH h
  have hacc := acc_of_good hB hgen hw0 hP hm hmle H0 (finite_low hw0 hP H0) c hc
  obtain ⟨Γf, τ', ε', f', N', hf, h1, h2⟩ := run_extend hB hgen hw0 hP H0 c hacc hc h
  obtain ⟨hτ, hε⟩ := run_count hB hgen hw0 hP hm hmle H0 Γ hH hf
  have hlen := run_len h
  have hfire := run_fire hB hgen hw0 hP hmle h
  have hlow : ∑ _i : Fin n, hmin ≤ ∑ i, ev φ (c.1.1 i) :=
    Finset.sum_le_sum fun i _ => hmle _ (c.1.2.pos i)
  have hup : ∑ i, ev φ (Γ.1 i) ≤ ∑ _i : Fin n, H0 := Finset.sum_le_sum fun i _ => hH i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlow hup
  have hf' : (f : ℝ) ≤ n * (H0 - hmin) / hmin := by
    rw [le_div_iff₀ hm]; nlinarith
  have hN : N ≤ τ + f + 3 * ε + 1 := by omega
  have hNR : (N : ℝ) ≤ τ + f + 3 * ε + 1 := by exact_mod_cast hN
  have hτ' : (τ : ℝ) ≤ τ' := by exact_mod_cast h1
  have hε' : (ε : ℝ) ≤ ε' := by exact_mod_cast h2
  linarith

end Count

end Accel

end QuiverMutation
