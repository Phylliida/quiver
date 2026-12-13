import QuiverMutation.CounterSim.Branch
import QuiverMutation.CounterSim.Gates
import QuiverMutation.CounterSim.SiteMove
import QuiverMutation.CounterSim.Local

/-!
# The matrix construction (P6 proof, §2)

`docs/prover-prompts-2026-12-08/P6-PROOF.md`, §2.

* Sites `Site m s = (Gate (Br s) × LSite) ⊕ Coord m s` (gate blocks of 23 sites, then the readout).
* `Esite M`: the skew matrix `E` of §§2.2–2.3 (magnitudes (2)–(3), signs, `U(α, β)`).
* Outside rows `Row m s = Fin 3 ⊕ Site m s` (data `0`, control `1`, phase `2`, markers), the unscaled
  rows `xrow N` (averages) and `yrow z u` (differences) of §2.4, the scales `gsc`.
* Vertices `Vtx m s = (Bool × Site m s) × Bool ⊕ Option (Row m s)` (copy, site, member; outside rows;
  `none` is the guard), and `Bst M z u N` (the state matrix), `Bmat M C = B(C)` of (5).
-/

namespace CounterSim

open QuiverMutation Tang Matrix

variable {m s : ℕ}

/-- Sites: gate sites `(i, x)` and readout sites `a`. -/
abbrev Site (m s : ℕ) := (Gate (Br s) × LSite) ⊕ Coord m s

instance instDecEqGL : DecidableEq (Gate (Br s) × LSite) := instDecidableEqProd
instance instDecEqSite : DecidableEq (Site m s) := instDecidableEqSum

/-- Outside rows: `inl 0` data, `inl 1` control, `inl 2` phase, `inr a` the marker of site `a`. -/
abbrev Row (m s : ℕ) := Fin 3 ⊕ Site m s

/-- Vertices: active `((copy, site), member)`, then outside rows and the guard (`none`). -/
abbrev Vtx (m s : ℕ) := (Bool × Site m s) × Bool ⊕ Option (Row m s)

/-! ### Indices -/

/-- Branch numbering (`< 4s + 1`). -/
def brIdx : Br s → ℕ
  | none => 0
  | some (q, e, k) => 1 + 4 * q.val + 2 * e.toNat + k.toNat

lemma brIdx_injective : Function.Injective (brIdx (s := s)) := by
  intro r r' h
  rcases r with _ | ⟨q, e, k⟩ <;> rcases r' with _ | ⟨q', e', k'⟩
  · rfl
  · simp only [brIdx] at h; omega
  · simp only [brIdx] at h; omega
  · simp only [brIdx] at h
    have : q.val = q'.val ∧ e = e' ∧ k = k' := by
      cases e <;> cases e' <;> cases k <;> cases k' <;> simp at h ⊢ <;> omega
    obtain ⟨hq, rfl, rfl⟩ := this
    rw [Fin.ext hq]

/-- `i` comes first in the orientation of §2.3: `A` before `B`, earlier before later. -/
def canon (i j : Gate (Br s)) : Prop :=
  (i.2 = false ∧ j.2 = true) ∨ (i.2 = j.2 ∧ brIdx i.1 < brIdx j.1)

instance (i j : Gate (Br s)) : Decidable (canon i j) := by unfold canon; infer_instance

lemma canon_asymm {i j : Gate (Br s)} (h : canon i j) : ¬ canon j i := by
  unfold canon at *
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rintro (⟨h3, _⟩ | ⟨h3, _⟩) <;> simp_all
  · rintro (⟨h3, h4⟩ | ⟨_, h4⟩)
    · simp_all
    · omega

lemma canon_total {i j : Gate (Br s)} (hij : i ≠ j) (h : ¬ canon i j) : canon j i := by
  obtain ⟨r, a⟩ := i
  obtain ⟨r', b⟩ := j
  unfold canon at *
  simp only at h ⊢
  rcases lt_trichotomy (brIdx r) (brIdx r') with hlt | heq | hgt
  · cases a <;> cases b <;> simp_all
  · have := brIdx_injective heq; subst this
    cases a <;> cases b <;> simp_all
  · cases a <;> cases b <;> simp_all

/-! ### The skew matrix `E` -/

variable (M : Machine m s)

/-- Magnitudes `L_ij = H h h^T + R_ij` (2). -/
def Lmag (i j : Gate (Br s)) (x y : LSite) : ℤ :=
  H * hl x * hl y + Rl (decide (i.2 = j.2)) (decide (i.1 = j.1)) x y

/-- `b = ℓ_{rg}(d_t)`. -/
def bco (r : Br s) (g : Fin 3) (t : Br s) : ℤ := M.ell r g (M.dsp t)

/-- Signs between two gates in the canonical orientation (§2.3). -/
def sgnC (i j : Gate (Br s)) : LSite → LSite → ℤ
  | .inr _, .inr _ => 1
  | .inl (_, p), .inr _ => alt p
  | .inr _, .inl (_, q) => alt q
  | .inl (g, p), .inl (g', q) =>
    if i.2 = j.2 then 1
    else if g' = 0 then Umat (M.lam i.1 g) (bco M i.1 g j.1).sign p q
    else if g' = 1 then Umat (M.lam i.1 g) (bco M i.1 g j.1 - (bco M i.1 g j.1).sign) p q
    else 1

/-- Gate-to-gate entries of `E`. -/
def Egg (i j : Gate (Br s)) (x y : LSite) : ℤ :=
  if i = j then 0
  else if canon i j then sgnC M i j x y * Lmag i j x y
  else -(sgnC M j i y x * Lmag j i y x)

/-- Gate-to-readout signs: positive, except `-(d_t)_a w` from the first group of `B_t`. -/
def sgnR (i : Gate (Br s)) (x : LSite) (a : Coord m s) : ℤ :=
  match x with
  | .inl (g, p) => if i.2 = true ∧ g = 0 ∧ M.dsp i.1 a ≠ 0 then -(M.dsp i.1 a) * wv p else 1
  | .inr _ => 1

/-- The skew matrix `E` on sites. -/
def Esite : Matrix (Site m s) (Site m s) ℤ := fun a b =>
  match a, b with
  | .inl (i, x), .inl (j, y) => Egg M i j x y
  | .inl (i, x), .inr c => sgnR M i x c * (H * hl x)
  | .inr c, .inl (i, x) => -(sgnR M i x c * (H * hl x))
  | .inr _, .inr _ => 0

lemma Egg_skew (i j : Gate (Br s)) (x y : LSite) : Egg M j i y x = -Egg M i j x y := by
  unfold Egg
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg (Ne.symm hij), if_neg hij]
    by_cases hc : canon i j
    · rw [if_neg (canon_asymm hc), if_pos hc]
    · rw [if_pos (canon_total hij hc), if_neg hc, neg_neg]

theorem Esite_skew (a b : Site m s) : Esite M b a = -Esite M a b := by
  rcases a with ⟨i, x⟩ | c <;> rcases b with ⟨j, y⟩ | d
  · exact Egg_skew M i j x y
  · simp [Esite]
  · simp [Esite]
  · simp [Esite]

/-! ### Outside rows (§2.4) -/

/-- Averages of the unscaled outside rows at the sign pattern `N` (§2.4). -/
def xrow (N : Finset (Gate (Br s))) : Row m s → Site m s → ℤ
  | .inl o, .inl (i, x) =>
    if o = 0 then eps N * vl x
    else if o = 1 then chi N i * cl x
    else ll (chi N i) (tau N i) (rho N i) (eps N) x
  | .inl o, .inr _ => if o = 1 then 1 else 0
  | .inr _, _ => 0

/-- Differences of the unscaled outside rows at `(z, u)` (§2.4). -/
def yrow (z : Coord m s → ℤ) (u : ℤ) : Row m s → Site m s → ℤ
  | .inl o, .inl (i, .inl (g, _)) =>
    if o = 0 then 2 * H * (if i.2 then (if g = 2 then 0 else u) else M.ell i.1 g z) else 0
  | .inl _, .inl (_, .inr _) => 0
  | .inl o, .inr a => if o = 0 then 2 * H * z a else 0
  | .inr b, a => if (a : Site m s) = b then 1 else 0

/-- Local site numbering (`< 23`). -/
def lIdx : LSite → ℕ
  | .inl (g, p) => 4 * g.val + p.val
  | .inr k => 12 + k.val

/-- Coordinate numbering (`< m + 2s + 1`). -/
def coordIdx : Coord m s → ℕ
  | .inl i => i.val
  | .inr none => m
  | .inr (some (q, e)) => m + 1 + 2 * q.val + e.toNat

/-- Site numbering (`< n_s = 46 J + k`). -/
def siteIdx : Site m s → ℕ
  | .inl ((r, b), x) => 23 * (2 * brIdx r + b.toNat) + lIdx x
  | .inr a => 46 * (4 * s + 1) + coordIdx a

/-- Row numbers `j = 1, …, n_s + 3`. -/
def rowIdx : Row m s → ℕ
  | .inl o => o.val + 1
  | .inr a => siteIdx a + 4

/-- The scale `g_j = 2 (1 + 26 j)`. -/
def gsc (o : Row m s) : ℤ := 2 * (1 + 26 * (rowIdx o : ℤ))

/-! ### The full matrix (5) -/

/-- Scaled averages, with the zero guard row. -/
def Xs (N : Finset (Gate (Br s))) : Option (Row m s) → Site m s → ℤ
  | none, _ => 0
  | some o, a => gsc o * xrow N o a

/-- Scaled differences, with the zero guard row. -/
def Ys (z : Coord m s → ℤ) (u : ℤ) : Option (Row m s) → Site m s → ℤ
  | none, _ => 0
  | some o, a => gsc o * yrow M z u o a

/-- The outside block: only the guard attachments `∓ 2 g`. -/
def Wg : Matrix (Option (Row m s)) (Option (Row m s)) ℤ := fun o o' =>
  match o, o' with
  | some o, none => -(2 * gsc o)
  | none, some o => 2 * gsc o
  | _, _ => 0

lemma Wg_skew (o o' : Option (Row m s)) : Wg o' o = -Wg o o' := by
  rcases o with _ | o <;> rcases o' with _ | o' <;> simp [Wg]

/-- Flips: gate sites of negative gates are exchanged. -/
def flipS (N : Finset (Gate (Br s))) : Site m s → Bool
  | .inl (i, _) => decide (i ∈ N)
  | .inr _ => false

/-- The state matrix at `(z, u, N)`. -/
def Bst (z : Coord m s → ℤ) (u : ℤ) (N : Finset (Gate (Br s))) : Matrix (Vtx m s) (Vtx m s) ℤ :=
  Msite (dblE (Esite M)) (fun x => flipS N x.2) (dbl (Xs N)) (dbl (Ys M z u)) Wg

/-- **The matrix `B(C)` of (5)**, on the natural vertex type. -/
def Bmat (C : Config m s) : Matrix (Vtx m s) (Vtx m s) ℤ := Bst M (enc (liftC C)) 0 ∅

end CounterSim
