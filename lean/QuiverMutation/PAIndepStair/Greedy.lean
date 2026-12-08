import QuiverMutation.PAIndepStair.Cut

/-!
# The greedy property of the cut

`docs/formalization-survey/mira2/STAIR-BLUEPRINT.md` §2 (d); agent MIRA2S. Our own proof of the analogue of
A. Kapila (hexagonmath.org 2611.00281v1), Lemma 6.11 and Proposition 6.12, for the smoothed process of
Mira-Cult/math `machines/M26/PROOF.md` §3 ("candidate closure and optimum").

* `Below f i V`: `V` never exceeds the stream `f` (from index `i`) at a first difference;
* `clip_max`: `clip f i r` is the lexicographically largest word of cost `≤ r` below `f`;
* `greedy`: for a zero-led canonical `sz λ = Û ++ [c]`, `c > 0`, the word
  `Û ++ (c-1) :: clip (B^∞) (n+1)` is canonical, below `sz λ`, and above every canonical word below `sz λ`
  of cost `≤ cost (sz λ) + n`.
-/

namespace PAIndepStair

open PAIndep PAIndep.CNF

/-- `V` does not exceed the stream `f` (read from index `i`). -/
def Below (f : ℕ → ℕ) : ℕ → Word → Prop
  | _, [] => True
  | i, v :: V => v < f i ∨ (v = f i ∧ Below f (i + 1) V)

/-- The first `L` digits of the stream `f` from index `i`. -/
def spre (f : ℕ → ℕ) (i : ℕ) : ℕ → Word
  | 0 => []
  | L + 1 => f i :: spre f (i + 1) L

@[simp] theorem length_spre (f : ℕ → ℕ) : ∀ (i L : ℕ), (spre f i L).length = L
  | _, 0 => rfl
  | i, L + 1 => by simp [spre, length_spre f (i + 1) L]

theorem spre_add (f : ℕ → ℕ) : ∀ (i a b : ℕ), spre f i (a + b) = spre f i a ++ spre f (i + a) b
  | i, 0, b => by simp [spre]
  | i, a + 1, b => by
      rw [show a + 1 + b = (a + b) + 1 by omega]
      simp only [spre, List.cons_append]
      rw [spre_add f (i + 1) a b, show i + 1 + a = i + (a + 1) by omega]

theorem spre_eq_map (f : ℕ → ℕ) : ∀ (i L : ℕ), spre f i L = (List.range L).map (fun k => f (i + k))
  | _, 0 => rfl
  | i, L + 1 => by
      rw [spre, spre_eq_map f (i + 1) L, List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, Nat.add_zero]
      congr 1
      apply List.map_congr_left
      intro k _
      simp only [Function.comp]
      congr 1
      omega

theorem spre_cyc_block (B : Word) (m : ℕ) : spre (cyc B) (m * B.length) B.length = B := by
  rw [spre_eq_map]
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_map, List.getElem_range, cyc]
    rw [Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt h2, List.getD_eq_getElem _ _ h2]

theorem rp_eq_spre (B : Word) : ∀ m, rp B m = spre (cyc B) 0 (m * B.length)
  | 0 => by simp [spre]
  | m + 1 => by
      rw [rp_succ', rp_eq_spre B m, Nat.succ_mul, spre_add, Nat.zero_add, spre_cyc_block]

/-- Words exceeding the stream lie above all long prefixes of it. -/
theorem spre_lt_of_not_below (f : ℕ → ℕ) : ∀ (V : Word) (i L : ℕ), ¬ Below f i V → V.length ≤ L →
    spre f i L < V
  | [], _, _, h, _ => absurd trivial h
  | v :: V, i, L, h, hL => by
      obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by simp at hL; omega⟩
      simp only [Below, not_or, not_and] at h
      rw [spre, List.cons_lt_cons_iff]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt h.1) with h1 | h1
      · exact .inl h1
      · exact .inr ⟨h1, spre_lt_of_not_below f V (i + 1) L (h.2 h1.symm) (by simp at hL; omega)⟩

/-- **The clipped prefix is the largest word of its cost below the stream.** -/
theorem clip_max (f : ℕ → ℕ) : ∀ (V : Word) (i r : ℕ), Below f i V → cost V ≤ r →
    V < clip f i r ∨ V = clip f i r
  | [], i, r, _, _ => by
      cases r with
      | zero => exact .inr (clip_zero f i).symm
      | succ r =>
        obtain ⟨x, t, hx⟩ := List.exists_cons_of_ne_nil (clip_ne_nil f i (r + 1) (by omega))
        rw [hx]; exact .inl (List.nil_lt_cons _ _)
  | v :: V, i, r, hB, hc => by
      obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by simp at hc; omega⟩
      rw [clip_succ]
      simp only [cost_cons] at hc
      split_ifs with hf
      · rcases hB with hv | ⟨hv, hB⟩
        · exact .inl (List.Lex.rel hv)
        · subst hv
          rcases clip_max f V (i + 1) (r - f i) hB (by omega) with h | h
          · exact .inl (List.Lex.cons h)
          · exact .inr (by rw [h])
      · rcases Nat.lt_or_eq_of_le (show v ≤ r by omega) with hv | rfl
        · exact .inl (List.Lex.rel hv)
        · have : V = [] := by
            cases V with
            | nil => rfl
            | cons w W => simp only [cost_cons] at hc; omega
          exact .inr (by rw [this])

/-- The shape of a clipped prefix: stream digits, then one digit not above the stream. -/
theorem clip_struct (f : ℕ → ℕ) : ∀ (r i : ℕ), 0 < r →
    ∃ k d, clip f i r = spre f i k ++ [d] ∧ d ≤ f (i + k) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro i hr
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [clip_succ]
    split_ifs with hf
    · rcases Nat.eq_zero_or_pos (r - f i) with h0 | hpos
      · refine ⟨0, f i, ?_, by simp⟩
        rw [h0, clip_zero]; simp [spre]
      · obtain ⟨k, d, hk, hd⟩ := ih (r - f i) (by omega) (i + 1) hpos
        refine ⟨k + 1, d, ?_, by rw [show i + (k + 1) = i + 1 + k by omega]; exact hd⟩
        rw [hk]; simp [spre]
    · exact ⟨0, r, by simp [spre], by simp; omega⟩

/-! ### The greedy theorem -/

theorem blockB_ne_nil (U : Word) (c : ℕ) : blockB U c ≠ [] := by simp [blockB]

/-- **The cut is the size-greedy predecessor** (our analogue of Kapila, Proposition 6.12): for a zero-led
canonical word `sz λ = Û ++ [c]` with `c > 0` and any `n`, the word `C = Û ++ (c-1) :: clip (B^∞) (n+1)`
(`B = blockB Û c`) is canonical, lies below `sz λ`, and every canonical word below `sz λ` of cost at most
`cost (sz λ) + n` is lexicographically at most `C`. -/
theorem greedy {lam : CNF} (hlam : NF lam) {U : Word} {c : ℕ} (h : sz lam = U ++ [c]) (hc : 0 < c)
    (n : ℕ) :
    (∃ γ, NF γ ∧ sz γ = U ++ (c - 1) :: clip (cyc (blockB U c)) 0 (n + 1)) ∧
    U ++ (c - 1) :: clip (cyc (blockB U c)) 0 (n + 1) < sz lam ∧
    ∀ δ, NF δ → sz δ < sz lam → cost (sz δ) ≤ cost (sz lam) + n →
      ¬ U ++ (c - 1) :: clip (cyc (blockB U c)) 0 (n + 1) < sz δ := by
  obtain ⟨hcand, hcof⟩ := cut_struct hlam h hc
  set B := blockB U c with hBdef
  have hBlen : 1 ≤ B.length := by
    rcases List.exists_cons_of_ne_nil (blockB_ne_nil U c) with ⟨x, t, hx⟩
    rw [hBdef, hx]; simp
  refine ⟨?_, ?_, ?_⟩
  · -- the candidate is canonical: a lowered prefix of `cand U c (k+1)`
    obtain ⟨k, d, hk, hd⟩ := clip_struct (cyc B) (n + 1) 0 (by omega)
    obtain ⟨δ, hδ, hδq⟩ := hcand (k + 1)
    have hsplit : rp B (k + 1) = spre (cyc B) 0 k ++ [cyc B k] ++
        spre (cyc B) (k + 1) ((k + 1) * B.length - (k + 1)) := by
      have hkB : k + 1 ≤ (k + 1) * B.length := Nat.le_mul_of_pos_right _ hBlen
      rw [rp_eq_spre, show (k + 1) * B.length = k + 1 + ((k + 1) * B.length - (k + 1)) by
        omega, spre_add, spre_add]
      simp [spre]
    have hpre : sz δ = (U ++ (c - 1) :: (spre (cyc B) 0 k ++ [cyc B k])) ++
        spre (cyc B) (k + 1) ((k + 1) * B.length - (k + 1)) := by
      rw [hδq]; unfold cand; rw [← hBdef, hsplit]; simp
    obtain ⟨β, hβ, hβq⟩ := prefix_closed' hδ hpre
    rw [hk]
    rcases Nat.lt_or_eq_of_le hd with hd | rfl
    · obtain ⟨β', hβ', hβ'q⟩ := lower_closed hβ (P := U ++ (c - 1) :: spre (cyc B) 0 k)
        (d := cyc B k) (d' := d) (by rw [← hβq]; simp) (by simpa using hd)
      exact ⟨β', hβ', by rw [hβ'q]; simp⟩
    · exact ⟨β, hβ, by rw [← hβq]; simp⟩
  · rw [h]
    exact List.append_left_lt (List.Lex.rel (by omega))
  · intro δ hδ hlt hcost
    rw [h] at hlt
    rcases lex_append_cases hlt with h1 | ⟨V', hV', h1⟩
    · exact List.lt_asymm (h1 _)
    · rcases V' with _ | ⟨v, V''⟩
      · rw [hV', List.append_nil]
        exact (List.prefix_append U _).le
      · rw [List.cons_lt_cons_iff] at h1
        have hv : v < c := by
          rcases h1 with h1 | ⟨-, h1⟩
          · exact h1
          · exact absurd h1 (List.not_lt_nil (α := ℕ) _)
        rcases Nat.lt_or_eq_of_le (show v ≤ c - 1 by omega) with hv' | rfl
        · rw [hV']
          exact List.lt_asymm (List.append_left_lt (List.Lex.rel hv'))
        · -- the main case `sz δ = Û ++ (c-1) :: V''`
          have hcV : cost V'' ≤ n + 1 := by
            have := congrArg cost hV'
            rw [h] at hcost
            simp only [cost_append, cost_cons, cost_nil] at this hcost
            omega
          have hbelow : Below (cyc B) 0 V'' := by
            by_contra hnb
            obtain ⟨m₀, hm₀⟩ := hcof δ hδ (by rw [h]; exact hlt)
            have hm : m₀ ≤ m₀ + V''.length := Nat.le_add_right _ _
            have h2 : ¬ cand U c (m₀ + V''.length) < cand U c m₀ := (cand_prefix U c hm).le
            have h3 : cand U c (m₀ + V''.length) < sz δ := by
              rw [hV']; unfold cand
              refine List.append_left_lt (List.Lex.cons ?_)
              rw [← hBdef, rp_eq_spre]
              exact spre_lt_of_not_below _ V'' 0 _ hnb (by nlinarith)
            exact h2 (List.lt_trans h3 hm₀)
          rw [hV']
          rcases clip_max (cyc B) V'' 0 (n + 1) hbelow hcV with h4 | h4
          · exact List.lt_asymm (List.append_left_lt (List.Lex.cons h4))
          · rw [h4]; exact List.lt_irrefl _

end PAIndepStair
