import QuiverMutation.FeST.Cert
import QuiverMutation.FeST.Less3

/-!
# Mutation paths on encoded quivers (SURF4, FeST enumerations)

Quivers are encoded as in `FeST/Cert.lean` (`Cert.dec n c`: entry `(i, j)` is the 3-bit field
`3 (n i + j)` of `c`, minus 2).  This file computes mutations directly on codes:

* `encode n g`: the code with fields `g i j` (`encode_fld`: decoding is correct when all fields are `< 8`);
* `mNum`, `mSub`: entry `(i, j)` of `μ_k (dec c)` is `mNum − mSub − 2` (`mutate_dec_apply`);
* `mutOK n c k`: all entries of `μ_k (dec c)` lie in `[-2, 2]`; then `mutCode n c k` encodes `μ_k (dec c)`
  (`dec_mutCode`); if `mutOK` fails, `μ_k (dec c)` has an entry of absolute value `≥ 3` (`big_of_not_mutOK`);
* path certificates: `infOK` (a mutation path to an entry of absolute value `≥ 3`, `infOK_sound`) and
  `eqOK` (a mutation path to a relabelling of a target code, `eqOK_sound`).
-/

namespace QuiverMutation.FeST.Enum

open QuiverMutation QuiverMutation.FeST.Cert

/-! ### Encoding -/

/-- `Σ_{t < T} g (t / n) (t % n) · 8 ^ t`. -/
def encAux (n : ℕ) (g : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => encAux n g t + (g (t / n) (t % n) <<< (3 * t))

/-- The code with fields `g i j`, `i, j < n`. -/
def encode (n : ℕ) (g : ℕ → ℕ → ℕ) : ℕ := encAux n g (n * n)

lemma shl3 (x t : ℕ) : x <<< (3 * t) = x * 8 ^ t := by
  rw [Nat.shiftLeft_eq, pow_mul]; norm_num

lemma encAux_lt (n : ℕ) (g : ℕ → ℕ → ℕ) (T : ℕ) (hg : ∀ s < T, g (s / n) (s % n) < 8) :
    encAux n g T < 8 ^ T := by
  induction T with
  | zero => simp [encAux]
  | succ T ih =>
    have h1 := ih (fun s hs => hg s (by omega))
    have h2 := hg T (by omega)
    simp only [encAux, shl3, pow_succ]
    nlinarith [pow_pos (by norm_num : (0 : ℕ) < 8) T]

lemma encAux_digit (n : ℕ) (g : ℕ → ℕ → ℕ) (T : ℕ) (hg : ∀ s < T, g (s / n) (s % n) < 8) (t : ℕ)
    (ht : t < T) : encAux n g T / 8 ^ t % 8 = g (t / n) (t % n) := by
  induction T with
  | zero => omega
  | succ T ih =>
    simp only [encAux, shl3]
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h | rfl
    · have e : g (T / n) (T % n) * 8 ^ T = (g (T / n) (T % n) * 8 ^ (T - t - 1) * 8) * 8 ^ t := by
        have h8 : (8 : ℕ) ^ T = 8 ^ (T - t - 1) * 8 * 8 ^ t := by
          rw [← pow_succ, ← pow_add]; congr 1; omega
        rw [h8]; ring
      rw [e, Nat.add_mul_div_right _ _ (pow_pos (by norm_num) t), Nat.add_mul_mod_self_right]
      exact ih (fun s hs => hg s (by omega)) h
    · have hlt := encAux_lt n g t (fun s hs => hg s (by omega))
      rw [Nat.add_mul_div_right _ _ (pow_pos (by norm_num) t), Nat.div_eq_of_lt hlt, zero_add]
      exact Nat.mod_eq_of_lt (hg t (by omega))

lemma fld_encode (n : ℕ) (g : ℕ → ℕ → ℕ) (hg : ∀ i < n, ∀ j < n, g i j < 8) {i j : ℕ} (hi : i < n)
    (hj : j < n) : fld n (encode n g) i j = g i j := by
  have hn : 0 < n := by omega
  have ht : n * i + j < n * n := by nlinarith
  have hg' : ∀ s < n * n, g (s / n) (s % n) < 8 := fun s hs =>
    hg _ (Nat.div_lt_of_lt_mul hs) _ (Nat.mod_lt _ hn)
  unfold fld encode
  rw [show (7 : ℕ) = 2 ^ 3 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
    pow_mul, show (2 : ℕ) ^ 3 = 8 by norm_num, encAux_digit n g _ hg' _ ht]
  congr 1
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hj, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

/-! ### Mutation on codes -/

/-- Entry `(i, j)` of `μ_k (dec c)` is `mNum − mSub − 2`. -/
def mNum (n c k i j : ℕ) : ℕ :=
  if i = k ∨ j = k then 4 else fld n c i j + (fld n c i k - 2) * (fld n c k j - 2)

/-- See `mNum`. -/
def mSub (n c k i j : ℕ) : ℕ :=
  if i = k ∨ j = k then fld n c i j else (2 - fld n c i k) * (2 - fld n c k j)

/-- The value `a − b − 2` lies in `[-2, 2]`. -/
def inR (a b : ℕ) : Bool := decide (b ≤ a) && decide (a ≤ b + 4)

/-- All entries of `μ_k (dec c)` lie in `[-2, 2]`. -/
def mutOK (n c k : ℕ) : Bool := allBelow n (fun i => allBelow n (fun j => inR (mNum n c k i j) (mSub n c k i j)))

/-- The code of `μ_k (dec c)` (meaningful when `mutOK n c k`). -/
def mutCode (n c k : ℕ) : ℕ := encode n (fun i j => mNum n c k i j - mSub n c k i j)

lemma mutate_dec_apply {n c k : ℕ} (hk : k < n) (i j : Fin n) :
    mutate ⟨k, hk⟩ (dec n c) i j = (mNum n c k i j : ℤ) - mSub n c k i j - 2 := by
  have e1 : (i = ⟨k, hk⟩ ∨ j = ⟨k, hk⟩) ↔ (i.1 = k ∨ j.1 = k) := by simp [Fin.ext_iff]
  simp only [mutate, mNum, mSub, dec, ent]
  by_cases h : i.1 = k ∨ j.1 = k
  · rw [if_pos (e1.2 h), if_pos h, if_pos h]; push_cast; ring
  · rw [if_neg (fun h' => h (e1.1 h')), if_neg h, if_neg h]
    simp only [pos_fld, pos_neg_fld]
    push_cast; ring

lemma dec_mutCode {n c k : ℕ} (hk : k < n) (h : mutOK n c k = true) :
    dec n (mutCode n c k) = mutate ⟨k, hk⟩ (dec n c) := by
  have hR : ∀ i < n, ∀ j < n, mSub n c k i j ≤ mNum n c k i j ∧ mNum n c k i j ≤ mSub n c k i j + 4 := by
    intro i hi j hj
    have := (allBelow_iff _ _).1 ((allBelow_iff _ _).1 h i hi) j hj
    simpa [inR] using this
  funext i j
  rw [mutate_dec_apply hk, dec, ent, mutCode, fld_encode _ _ (fun i hi j hj => by have := hR i hi j hj; omega)
    i.2 j.2]
  have := hR i.1 i.2 j.1 j.2
  push_cast [this.1]; ring

lemma big_of_not_mutOK {n c k : ℕ} (hk : k < n) (h : mutOK n c k = false) :
    ∃ i j : Fin n, 3 ≤ |mutate ⟨k, hk⟩ (dec n c) i j| := by
  by_contra hne
  simp only [not_exists, not_le] at hne
  have : mutOK n c k = true := by
    refine (allBelow_iff _ _).2 (fun i hi => (allBelow_iff _ _).2 (fun j hj => ?_))
    have h1 := hne ⟨i, hi⟩ ⟨j, hj⟩
    rw [mutate_dec_apply hk] at h1
    dsimp only at h1
    simp only [inR, Bool.and_eq_true, decide_eq_true_eq]
    rw [abs_lt] at h1
    constructor <;> omega
  rw [this] at h; exact Bool.noConfusion h

/-! ### Path certificates -/

/-- A mutation path (vertex list) from `dec n c` whose last mutation produces an entry of absolute value
`≥ 3`, all earlier quivers having entries in `[-2, 2]`. -/
def infOK (n : ℕ) : ℕ → List ℕ → Bool
  | _, [] => false
  | c, [k] => decide (k < n) && !(mutOK n c k)
  | c, k :: k' :: ks => decide (k < n) && mutOK n c k && infOK n (mutCode n c k) (k' :: ks)

theorem infOK_sound {n : ℕ} : ∀ (c : ℕ) (ks : List ℕ), infOK n c ks = true →
    ∃ ks' : List (Fin n), ∃ i j : Fin n, 3 ≤ |mutateSeq ks' (dec n c) i j|
  | _, [], h => by simp [infOK] at h
  | c, [k], h => by
    simp only [infOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨i, j, hij⟩ := big_of_not_mutOK h.1 h.2
    exact ⟨[⟨k, h.1⟩], i, j, hij⟩
  | c, k :: k' :: ks, h => by
    simp only [infOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨ks', i, j, hij⟩ := infOK_sound (mutCode n c k) (k' :: ks) h.2
    refine ⟨⟨k, h.1.1⟩ :: ks', i, j, ?_⟩
    rw [dec_mutCode h.1.1 h.1.2] at hij
    simpa [mutateSeq] using hij

/-- `dec n c = relabel π (dec n cT)` with `π` encoded by `p`. -/
def relOK (n c p cT : ℕ) : Bool :=
  permOK n p && allBelow n (fun i => allBelow n (fun j => fld n c i j == fld n cT (pE p i) (pE p j)))

lemma relOK_sound {n c p cT : ℕ} (h : relOK n c p cT = true) :
    ∃ π : Equiv.Perm (Fin n), dec n c = relabel π (dec n cT) := by
  simp only [relOK, Bool.and_eq_true] at h
  refine ⟨perm h.1, ?_⟩
  funext i j
  have := (allBelow_iff _ _).1 ((allBelow_iff _ _).1 h.2 i.1 i.2) j.1 j.2
  simp only [beq_iff_eq] at this
  simp only [relabel_apply, dec, ent, perm_apply, this]

/-- A mutation path (all quivers with entries in `[-2, 2]`) from `dec n c` to a relabelling of `dec n cT`. -/
def eqOK (n : ℕ) : ℕ → List ℕ → ℕ → ℕ → Bool
  | c, [], p, cT => relOK n c p cT
  | c, k :: ks, p, cT => decide (k < n) && mutOK n c k && eqOK n (mutCode n c k) ks p cT

theorem eqOK_sound {n : ℕ} : ∀ (c : ℕ) (ks : List ℕ) (p cT : ℕ), eqOK n c ks p cT = true →
    MutEquiv (dec n c) (dec n cT)
  | c, [], p, cT, h => by
    obtain ⟨π, hπ⟩ := relOK_sound h
    exact ⟨[], π, hπ⟩
  | c, k :: ks, p, cT, h => by
    simp only [eqOK, Bool.and_eq_true, decide_eq_true_eq] at h
    have h2 := eqOK_sound (mutCode n c k) ks p cT h.2
    rw [dec_mutCode h.1.1 h.1.2] at h2
    exact MutEquiv.trans ⟨[⟨k, h.1.1⟩], 1, rfl⟩ h2

/-- A certificate for one candidate: an infiniteness path, or an equivalence path to target number `t`. -/
inductive Ct
  | inf (ks : List ℕ)
  | eq (ks : List ℕ) (p : ℕ) (t : ℕ)

/-- Checking one certificate. -/
def ctOK (n c : ℕ) (targets : List ℕ) : Ct → Bool
  | .inf ks => infOK n c ks
  | .eq ks p t => match targets[t]? with
    | some cT => eqOK n c ks p cT
    | none => false

theorem ctOK_sound {n c : ℕ} {targets : List ℕ} {ct : Ct} (h : ctOK n c targets ct = true) :
    (∃ ks' : List (Fin n), ∃ i j : Fin n, 3 ≤ |mutateSeq ks' (dec n c) i j|) ∨
      ∃ cT ∈ targets, MutEquiv (dec n c) (dec n cT) := by
  cases ct with
  | inf ks => exact Or.inl (infOK_sound c ks h)
  | eq ks p t =>
    simp only [ctOK] at h
    split at h
    · rename_i cT hcT
      exact Or.inr ⟨cT, List.mem_of_getElem? hcT, eqOK_sound c ks p cT h⟩
    · exact absurd h (by simp)

end QuiverMutation.FeST.Enum
