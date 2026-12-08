import QuiverMutation.PAIndep.Growth
import QuiverMutation.PAIndepStair.Word

/-!
# Smoothed canonical words of ordinals below `ε₀`

`docs/formalization-survey/mira2/STAIR-BLUEPRINT.md` §2; agent MIRA2S. Our own replacement for the worm
normal forms of A. Kapila (hexagonmath.org 2611.00281v1, §§6.2–6.3) and the smoothed class `SF` of
Mira-Cult/math (`machines/M26/PROOF.md` §3): a single map from Cantor normal forms to words.

* `lift W` adds `1` to every digit.
* `sz α` (the **zero-led word**): `sz 0 = []`, `sz (ω^e·(n+1) + a) = (0 :: lift (sz e))^(n+1) ++ sz a`. Every
  term `ω^e` contributes `0 :: lift (sz e)`; so `sz` is additive on normal sums.
* `sig α` (the **smoothed canonical word**, `σ` of the blueprint): `sz α`, without its leading `0` when the
  leading exponent of `α` is positive. `SF` is the range of `sig`.

Main results: `sz_lt`, `sig_lt` (strict monotonicity: the ordinal order becomes the lexicographic order of
words), `sig_lt_iff`, `sig_injective`, `smooth_sig` (canonical words are smooth), cost formulas.
-/

namespace PAIndepStair

open PAIndep PAIndep.CNF

/-! ### Lifting -/

/-- Add `1` to every digit. -/
def lift (W : Word) : Word := W.map (· + 1)

@[simp] theorem lift_nil : lift [] = [] := rfl
@[simp] theorem lift_cons (w : ℕ) (W : Word) : lift (w :: W) = (w + 1) :: lift W := rfl
@[simp] theorem lift_append (U V : Word) : lift (U ++ V) = lift U ++ lift V := List.map_append ..
@[simp] theorem length_lift (W : Word) : (lift W).length = W.length := List.length_map ..

theorem cost_lift (W : Word) : cost (lift W) = cost W + W.length := by
  induction W with
  | nil => rfl
  | cons w ws ih => simp [ih]; omega

/-- A word is *zero-led* if it is empty or starts with `0`. -/
def ZL (X : Word) : Prop := X = [] ∨ ∃ t, X = 0 :: t

/-- **Lifted comparison.** If `s < t` and `X` is zero-led, then `lift s ++ X < lift t ++ Y`. -/
theorem lift_append_lt {s t : Word} (h : s < t) {X : Word} (hX : ZL X) (Y : Word) :
    lift s ++ X < lift t ++ Y := by
  rw [← List.lex_lt] at h ⊢
  induction h with
  | nil =>
    rcases hX with rfl | ⟨X', rfl⟩
    · exact List.Lex.nil
    · exact List.Lex.rel (Nat.succ_pos _)
  | cons _ ih => exact List.Lex.cons ih
  | rel hab => exact List.Lex.rel (by simpa using hab)

/-! ### Zero-led canonical words -/

/-- The zero-led canonical word of a Cantor normal form. -/
def sz : CNF → Word
  | zero => []
  | term e n a => (List.replicate (n + 1) (0 :: lift (sz e))).flatten ++ sz a

@[simp] theorem sz_zero : sz zero = [] := rfl
theorem sz_term (e : CNF) (n : ℕ) (a : CNF) :
    sz (term e n a) = (List.replicate (n + 1) (0 :: lift (sz e))).flatten ++ sz a := rfl

theorem sz_term' (e : CNF) (n : ℕ) (a : CNF) :
    sz (term e n a) = 0 :: (lift (sz e) ++ ((List.replicate n (0 :: lift (sz e))).flatten ++ sz a)) := by
  rw [sz_term, List.replicate_succ]
  simp

theorem zl_rep_append (B : Word) (n : ℕ) {X : Word} (hX : ZL X) :
    ZL ((List.replicate n (0 :: B)).flatten ++ X) := by
  cases n with
  | zero => simpa using hX
  | succ n => exact .inr ⟨B ++ ((List.replicate n (0 :: B)).flatten ++ X), by rw [List.replicate_succ]; simp⟩

theorem zl_sz : ∀ α : CNF, ZL (sz α)
  | zero => .inl rfl
  | term e n a => .inr ⟨_, sz_term' e n a⟩

theorem sz_term_ne_nil (e : CNF) (n : ℕ) (a : CNF) : sz (term e n a) ≠ [] := by
  rw [sz_term']; simp

theorem sz_lt_aux : ∀ (m : ℕ) {α β : CNF}, sizeOf α + sizeOf β ≤ m → NF α → lt α β → sz α < sz β := by
  intro m
  induction m with
  | zero =>
    intro α β hm _ _
    cases α <;> simp at hm
  | succ m ih =>
    intro α β hm hα h
    match α, β, hα, h with
    | zero, zero, _, h => exact absurd h id
    | zero, term e n a, _, _ =>
      rw [sz_term']; exact List.nil_lt_cons _ _
    | term _ _ _, zero, _, h => exact absurd h id
    | term e n a, term e' n' a', hα, h =>
      simp only [CNF.term.sizeOf_spec] at hm
      rcases h with he | ⟨rfl, hn | ⟨rfl, ha⟩⟩
      · have ih' := ih (by omega) hα.exp he
        rw [sz_term', sz_term', List.cons_lt_cons_iff]
        exact .inr ⟨rfl, lift_append_lt ih' (zl_rep_append _ n (zl_sz a)) _⟩
      · rw [sz_term e n a, sz_term e n' a']
        obtain ⟨d, rfl⟩ : ∃ d, n' = n + (d + 1) := ⟨n' - n - 1, by omega⟩
        have hrep : List.replicate (n + (d + 1) + 1) (0 :: lift (sz e)) =
            List.replicate (n + 1) (0 :: lift (sz e)) ++
              ((0 :: lift (sz e)) :: List.replicate d (0 :: lift (sz e))) := by
          rw [show n + (d + 1) + 1 = (n + 1) + (d + 1) by omega, List.replicate_add]; rfl
        rw [hrep, List.flatten_append, List.append_assoc]
        refine List.append_left_lt ?_
        simp only [List.flatten_cons, List.append_assoc, List.cons_append]
        cases a with
        | zero => exact List.nil_lt_cons _ _
        | term ea k b =>
          simp only [CNF.term.sizeOf_spec] at hm
          have ih' := ih (by omega) hα.tail.exp hα.expLt
          rw [sz_term', List.cons_lt_cons_iff]
          exact .inr ⟨rfl, lift_append_lt ih' (zl_rep_append _ k (zl_sz b)) _⟩
      · have ih' := ih (by omega) hα.tail ha
        rw [sz_term, sz_term]
        exact List.append_left_lt ih'

/-- **The zero-led word is strictly monotone** (for a normal-form left argument). -/
theorem sz_lt {α β : CNF} (hα : NF α) (h : lt α β) : sz α < sz β :=
  sz_lt_aux _ le_rfl hα h

/-! ### Smoothed canonical words -/

/-- The smoothed canonical word: `sz α` without its leading `0` when the leading exponent is positive. -/
def sig : CNF → Word
  | zero => []
  | term zero n a => sz (term zero n a)
  | term (term f p b) n a => (sz (term (term f p b) n a)).tail

theorem sig_inf (f : CNF) (p : ℕ) (b : CNF) (n : ℕ) (a : CNF) :
    sig (term (term f p b) n a) = lift (sz (term f p b)) ++
      ((List.replicate n (0 :: lift (sz (term f p b)))).flatten ++ sz a) := by
  simp only [sig, sz_term' (term f p b) n a, List.tail_cons]

theorem sig_ne_nil : ∀ (e : CNF) (n : ℕ) (a : CNF), sig (term e n a) ≠ []
  | zero, n, a => sz_term_ne_nil _ _ _
  | term f p b, n, a => by
      rw [sig_inf, sz_term']; simp

/-- **The smoothed canonical word is strictly monotone**: the ordinal order is the lexicographic order. -/
theorem sig_lt : ∀ {α β : CNF}, NF α → lt α β → sig α < sig β
  | zero, zero, _, h => absurd h id
  | zero, term e n a, _, _ => by
      obtain ⟨x, t, hx⟩ := List.exists_cons_of_ne_nil (sig_ne_nil e n a)
      rw [hx]; exact List.nil_lt_cons _ _
  | term _ _ _, zero, _, h => absurd h id
  | term zero n a, term zero n' a', hα, h => sz_lt hα h
  | term zero n a, term (term f p b) n' a', hα, _ => by
      rw [sig_inf, sz_term' f p b]
      show sz (term zero n a) < _
      rw [sz_term' zero n a]
      simp only [lift_cons, List.cons_append]
      exact List.Lex.rel (Nat.succ_pos _)
  | term (term f p b) n a, term zero n' a', _, h => by
      rcases h with h | ⟨h, -⟩
      · exact absurd h (not_lt_zero _)
      · cases h
  | term (term f p b) n a, term (term f' p' b') n' a', hα, h => by
      have := sz_lt hα h
      rw [sz_term' (term f p b), sz_term' (term f' p' b'), List.cons_lt_cons_iff] at this
      rw [sig_inf, sig_inf]
      rcases this with h' | ⟨-, h'⟩
      · exact absurd h' (lt_irrefl 0)
      · exact h'

theorem sig_le {α β : CNF} (hα : NF α) (h : le α β) : sig α < sig β ∨ sig α = sig β := by
  rcases h with h | rfl
  · exact .inl (sig_lt hα h)
  · exact .inr rfl

/-- On normal forms, `sig` reflects the order. -/
theorem lt_of_sig_lt {α β : CNF} (hα : NF α) (hβ : NF β) (h : sig α < sig β) : lt α β := by
  rcases lt_trichotomy α β with h' | rfl | h'
  · exact h'
  · exact absurd h (List.lt_irrefl _)
  · exact absurd h (List.lt_asymm (sig_lt hβ h'))

theorem sig_lt_iff {α β : CNF} (hα : NF α) (hβ : NF β) : sig α < sig β ↔ lt α β :=
  ⟨lt_of_sig_lt hα hβ, sig_lt hα⟩

theorem le_of_sig_le {α β : CNF} (hα : NF α) (hβ : NF β) (h : ¬ sig β < sig α) : le α β := by
  rcases lt_trichotomy α β with h' | rfl | h'
  · exact .inl h'
  · exact .inr rfl
  · exact absurd (sig_lt hβ h') h

theorem sig_injective {α β : CNF} (hα : NF α) (hβ : NF β) (h : sig α = sig β) : α = β := by
  rcases lt_trichotomy α β with h' | h' | h'
  · exact absurd h (ne_of_lt (sig_lt hα h'))
  · exact h'
  · exact absurd h.symm (ne_of_lt (sig_lt hβ h'))
where
  ne_of_lt {u v : Word} (h : u < v) : u ≠ v := fun e => List.lt_irrefl u (e ▸ h)

/-! ### Smoothness -/

theorem smoothFrom_lift {p : ℕ} {W : Word} (h : SmoothFrom p W) : SmoothFrom (p + 1) (lift W) := by
  induction W generalizing p with
  | nil => trivial
  | cons w ws ih =>
    obtain ⟨h1, h2⟩ := h
    simp only [lift_cons, SmoothFrom]
    exact ⟨by omega, ih h2⟩

theorem smoothFrom_append : ∀ {p : ℕ} {U V : Word}, SmoothFrom p U → (∀ q, SmoothFrom q V) →
    SmoothFrom p (U ++ V)
  | p, [], V, _, hV => hV p
  | _, u :: us, V, ⟨h1, h2⟩, hV => ⟨h1, smoothFrom_append h2 hV⟩

theorem smoothFrom_zero_cons {q : ℕ} {t : Word} (h : SmoothFrom 0 t) : SmoothFrom q (0 :: t) :=
  ⟨Nat.zero_le _, h⟩

/-- Zero-led words are smooth after any digit, and so is their lift after `0`. -/
theorem smooth_sz : ∀ α : CNF, (∀ q, SmoothFrom q (sz α)) ∧ SmoothFrom 0 (lift (sz α))
  | zero => ⟨fun _ => trivial, trivial⟩
  | term e n a => by
      have he := smooth_sz e
      have ha := smooth_sz a
      have hB : ∀ (m : ℕ) {X : Word}, (∀ q, SmoothFrom q X) →
          ∀ q, SmoothFrom q ((List.replicate m (0 :: lift (sz e))).flatten ++ X) := by
        intro m
        induction m with
        | zero => intro X hX; simpa using hX
        | succ m ih =>
          intro X hX q
          rw [List.replicate_succ]
          simp only [List.flatten_cons, List.append_assoc, List.cons_append]
          exact smoothFrom_zero_cons (smoothFrom_append he.2 (ih hX))
      have h1 : ∀ q, SmoothFrom q (sz (term e n a)) := by
        rw [sz_term]; exact hB (n + 1) ha.1
      refine ⟨h1, ?_⟩
      have h2 := h1 0
      rw [sz_term'] at h2 ⊢
      simp only [lift_cons]
      exact ⟨le_refl _, smoothFrom_lift h2.2⟩

/-- **Canonical words are smooth.** -/
theorem smooth_sig : ∀ α : CNF, Smooth (sig α)
  | zero => trivial
  | term zero n a => (smooth_sz _).1 0
  | term (term f p b) n a => by
      rw [Smooth, sig_inf]
      refine smoothFrom_append (smooth_sz _).2 (fun q => ?_)
      cases n with
      | zero => simpa using (smooth_sz a).1 q
      | succ m => rw [← sz_term]; exact (smooth_sz _).1 q

/-! ### Costs -/

theorem cost_flatten_replicate (n : ℕ) (B : Word) :
    cost (List.replicate n B).flatten = n * cost B := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, cost_append, ih]; ring

theorem cost_sz_term (e : CNF) (n : ℕ) (a : CNF) :
    cost (sz (term e n a)) = (n + 1) * (cost (sz e) + (sz e).length + 1) + cost (sz a) := by
  rw [sz_term, cost_append, cost_flatten_replicate, cost_cons, cost_lift]
  ring

end PAIndepStair
