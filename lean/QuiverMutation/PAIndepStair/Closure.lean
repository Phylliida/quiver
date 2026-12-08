import QuiverMutation.PAIndepStair.Sigma

/-!
# Closure of the canonical words under prefixes and lowering

`docs/formalization-survey/mira2/STAIR-BLUEPRINT.md` §2 (b); agent MIRA2S. Our own proofs of the closure
facts behind A. Kapila (hexagonmath.org 2611.00281v1), Lemma 6.8, and Mira-Cult/math
`machines/M26/PROOF.md` §3 ("raw truncation and lowering in SF"), for zero-led canonical words `sz α`.

* `cterm e γ = ω^e + γ` (for `γ` with leading exponent `≤ e`), `sz_cterm`, `NF.cterm`;
* `sz_lt_iff`, `sz_injective`, `le_of_sz_le` (the order is reflected);
* `prefix_closed`: every prefix of `sz α` is some `sz β`;
* `lower_closed`: lowering the last digit of `sz α` gives some `sz β`.
-/

namespace PAIndepStair

open PAIndep PAIndep.CNF

/-- `ExpLe γ e`: `γ = 0` or the leading exponent of `γ` is `≤ e`. -/
def ExpLe : CNF → CNF → Prop
  | zero, _ => True
  | term f _ _, e => le f e

theorem ExpLe.of_le {a b e : CNF} (hb : ExpLe b e) (h : le a b) : ExpLe a e := by
  rcases h with h | rfl
  · cases a with
    | zero => trivial
    | term fa ka ca =>
      cases b with
      | zero => exact absurd h (not_lt_zero _)
      | term fb kb cb =>
        simp only [ExpLe] at hb ⊢
        rcases h with h | ⟨rfl, -⟩
        · exact .inl (lt_of_lt_of_le h hb)
        · exact hb
  · exact hb

theorem ExpLe.of_expLt {a e : CNF} (h : ExpLt a e) : ExpLe a e := by
  cases a with
  | zero => trivial
  | term f k b => exact .inl h

/-- `ω^e + γ`. -/
def cterm (e : CNF) : CNF → CNF
  | zero => term e 0 zero
  | term f k b => if f = e then term e (k + 1) b else term e 0 (term f k b)

theorem sz_cterm (e γ : CNF) : sz (cterm e γ) = (0 :: lift (sz e)) ++ sz γ := by
  cases γ with
  | zero => simp [cterm, sz_term]
  | term f k b =>
    simp only [cterm]
    split_ifs with h
    · subst h
      rw [sz_term, sz_term, List.replicate_succ, List.flatten_cons, List.append_assoc]
    · rw [sz_term]; simp

theorem _root_.PAIndep.CNF.NF.cterm {e γ : CNF} (he : NF e) (hγ : NF γ) (h : ExpLe γ e) : NF (cterm e γ) := by
  cases γ with
  | zero => exact .cons he .nil trivial
  | term f k b =>
    simp only [PAIndepStair.cterm]
    split_ifs with hf
    · subst hf; exact .cons hγ.exp hγ.tail hγ.expLt
    · rcases h with h | h
      · exact .cons he hγ h
      · exact absurd h hf

/-- The tail after the first `ω^e` of `ω^e·(n+1) + a`. -/
def rest (e : CNF) (n : ℕ) (a : CNF) : CNF :=
  match n with
  | 0 => a
  | m + 1 => term e m a

theorem sz_term_split (e : CNF) (n : ℕ) (a : CNF) :
    sz (term e n a) = (0 :: lift (sz e)) ++ sz (rest e n a) := by
  cases n with
  | zero => simp [rest, sz_term]
  | succ m => rw [sz_term, rest, sz_term, List.replicate_succ, List.flatten_cons, List.append_assoc]

theorem _root_.PAIndep.CNF.NF.rest {e : CNF} {n : ℕ} {a : CNF} (h : NF (term e n a)) : NF (rest e n a) := by
  cases n with
  | zero => exact h.tail
  | succ m => exact .cons h.exp h.tail h.expLt

theorem expLe_rest {e : CNF} {n : ℕ} {a : CNF} (h : NF (term e n a)) : ExpLe (rest e n a) e := by
  cases n with
  | zero => exact ExpLe.of_expLt h.expLt
  | succ m => exact .inr rfl

theorem sizeOf_rest_lt (e : CNF) (n : ℕ) (a : CNF) : sizeOf (rest e n a) < sizeOf (term e n a) := by
  cases n with
  | zero => simp only [rest, CNF.term.sizeOf_spec]; omega
  | succ m => simp only [rest, CNF.term.sizeOf_spec, sizeOf_nat]; omega

/-! ### The order is reflected -/

theorem lt_of_sz_lt {α β : CNF} (hα : NF α) (hβ : NF β) (h : sz α < sz β) : lt α β := by
  rcases lt_trichotomy α β with h' | rfl | h'
  · exact h'
  · exact absurd h (List.lt_irrefl _)
  · exact absurd h (List.lt_asymm (sz_lt hβ h'))

theorem sz_lt_iff {α β : CNF} (hα : NF α) (hβ : NF β) : sz α < sz β ↔ lt α β :=
  ⟨lt_of_sz_lt hα hβ, sz_lt hα⟩

theorem le_of_not_sz_lt {α β : CNF} (hα : NF α) (hβ : NF β) (h : ¬ sz β < sz α) : le α β := by
  rcases lt_trichotomy α β with h' | rfl | h'
  · exact .inl h'
  · exact .inr rfl
  · exact absurd (sz_lt hβ h') h

theorem sz_injective {α β : CNF} (hα : NF α) (hβ : NF β) (h : sz α = sz β) : α = β := by
  rcases lt_trichotomy α β with h' | h' | h'
  · exact absurd (h ▸ sz_lt hα h') (List.lt_irrefl _)
  · exact h'
  · exact absurd (h ▸ sz_lt hβ h') (List.lt_irrefl _)

/-- A prefix is lexicographically not larger. -/
theorem not_lt_take (l : Word) (k : ℕ) : ¬ l < l.take k :=
  (List.take_prefix k l).le

/-! ### Prefix closure -/

theorem prefix_closed_aux : ∀ (m : ℕ) (α : CNF), sizeOf α ≤ m → NF α →
    ∀ k, ∃ β, NF β ∧ (sz α).take k = sz β := by
  intro m
  induction m with
  | zero =>
    intro α hm _ k
    cases α with
    | zero => exact ⟨zero, .nil, by simp⟩
    | term e n a => simp at hm
  | succ m ih =>
    intro α hm hα k
    cases α with
    | zero => exact ⟨zero, .nil, by simp⟩
    | term e n a =>
      have hs := CNF.term.sizeOf_spec e n a
      rw [sz_term_split]
      by_cases hk : k ≤ (sz e).length + 1
      · cases k with
        | zero => exact ⟨zero, .nil, by simp⟩
        | succ j =>
          obtain ⟨e', he', hee⟩ := ih e (by omega) hα.exp j
          refine ⟨term e' 0 zero, .cons he' .nil trivial, ?_⟩
          rw [List.cons_append, List.take_succ_cons, List.take_append_of_le_length (by simp; omega),
            sz_term]
          simp [lift, ← List.map_take, hee]
      · obtain ⟨j, rfl⟩ : ∃ j, k = (sz e).length + 1 + j := ⟨k - ((sz e).length + 1), by omega⟩
        have hr := sizeOf_rest_lt e n a
        obtain ⟨γ', hγ', hγγ⟩ := ih (rest e n a) (by omega) hα.rest j
        refine ⟨cterm e γ', hα.exp.cterm hγ' ?_, ?_⟩
        · refine (expLe_rest hα).of_le (le_of_not_sz_lt hγ' hα.rest ?_)
          rw [← hγγ]; exact not_lt_take _ _
        · rw [sz_cterm, ← hγγ, List.take_append, List.take_of_length_le (by simp)]
          simp

/-- **Prefix closure**: every prefix of a zero-led canonical word is a zero-led canonical word. -/
theorem prefix_closed {α : CNF} (hα : NF α) (k : ℕ) : ∃ β, NF β ∧ (sz α).take k = sz β :=
  prefix_closed_aux _ α le_rfl hα k

theorem prefix_closed' {α : CNF} (hα : NF α) {P Q : Word} (h : sz α = P ++ Q) : ∃ β, NF β ∧ P = sz β := by
  obtain ⟨β, hβ, hb⟩ := prefix_closed hα P.length
  exact ⟨β, hβ, by rw [← hb, h]; simp⟩

/-! ### Lowering closure -/

theorem lower_closed_aux : ∀ (m : ℕ) (α : CNF), sizeOf α ≤ m → NF α →
    ∀ (P : Word) (d d' : ℕ), sz α = P ++ [d] → d' < d → ∃ β, NF β ∧ sz β = P ++ [d'] := by
  intro m
  induction m with
  | zero =>
    intro α hm _ P d d' h _
    cases α with
    | zero => simp at h
    | term e n a => simp at hm
  | succ m ih =>
    intro α hm hα P d d' h hd
    cases α with
    | zero => simp at h
    | term e n a =>
      have hs := CNF.term.sizeOf_spec e n a
      have hr := sizeOf_rest_lt e n a
      rw [sz_term_split] at h
      rcases List.eq_nil_or_concat (sz (rest e n a)) with hγ | ⟨P', x, hγ⟩
      all_goals try simp only [List.concat_eq_append] at hγ
      · rw [hγ, List.append_nil] at h
        -- the last digit is in the first block `0 :: lift (sz e)`
        rcases List.eq_nil_or_concat (sz e) with he | ⟨Q, q, he⟩
        all_goals try simp only [List.concat_eq_append] at he
        · rw [he] at h
          simp only [lift_nil] at h
          have : P = [] ∧ d = 0 := by
            rcases P with _ | ⟨p, P⟩
            · simp at h; exact ⟨rfl, h.symm⟩
            · simp at h
          omega
        · rw [he, lift_append] at h
          simp only [lift_cons, lift_nil] at h
          have hP : P = 0 :: lift Q ∧ d = q + 1 := by
            have h' : (0 :: lift Q) ++ [q + 1] = P ++ [d] := by simpa using h
            obtain ⟨h1, h2⟩ := List.append_inj' h' rfl
            exact ⟨h1.symm, by simpa using h2.symm⟩
          obtain ⟨rfl, rfl⟩ := hP
          cases d' with
          | zero =>
            obtain ⟨ep, hep, hepq⟩ := prefix_closed' hα.exp he
            refine ⟨cterm ep (term zero 0 zero), hep.cterm (.cons .nil .nil trivial) (zero_le _), ?_⟩
            rw [sz_cterm, ← hepq]
            simp [sz_term]
          | succ d'' =>
            obtain ⟨e'', he'', heq⟩ := ih e (by omega) hα.exp Q q d'' he (by omega)
            refine ⟨term e'' 0 zero, .cons he'' .nil trivial, ?_⟩
            rw [sz_term, heq]
            simp
      · rw [hγ] at h
        have hP : P = (0 :: lift (sz e)) ++ P' ∧ d = x := by
          have h' : ((0 :: lift (sz e)) ++ P') ++ [x] = P ++ [d] := by simpa using h
          obtain ⟨h1, h2⟩ := List.append_inj' h' rfl
          exact ⟨h1.symm, by simpa using h2.symm⟩
        obtain ⟨rfl, rfl⟩ := hP
        obtain ⟨γ'', hγ'', hγeq⟩ := ih (rest e n a) (by omega) hα.rest P' d d' hγ hd
        refine ⟨cterm e γ'', hα.exp.cterm hγ'' ?_, ?_⟩
        · refine (expLe_rest hα).of_le (.inl (lt_of_sz_lt hγ'' hα.rest ?_))
          rw [hγeq, hγ]
          exact List.append_left_lt (List.Lex.rel hd)
        · rw [sz_cterm, hγeq]; simp

/-- **Lowering closure**: lowering the last digit of a zero-led canonical word gives a zero-led canonical
word. -/
theorem lower_closed {α : CNF} (hα : NF α) {P : Word} {d d' : ℕ} (h : sz α = P ++ [d]) (hd : d' < d) :
    ∃ β, NF β ∧ sz β = P ++ [d'] :=
  lower_closed_aux _ α le_rfl hα P d d' h hd

end PAIndepStair
