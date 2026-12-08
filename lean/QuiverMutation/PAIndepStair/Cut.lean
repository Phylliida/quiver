import QuiverMutation.PAIndepStair.Closure

/-!
# The cut is the size-greedy predecessor

`docs/formalization-survey/mira2/STAIR-BLUEPRINT.md` §2 (c), (d); agent MIRA2S. Our own proofs, for zero-led
canonical words, of the facts behind A. Kapila (hexagonmath.org 2611.00281v1), Lemma 6.10 (cofinality),
Lemma 6.11 and Proposition 6.12 (the candidate is the size-greedy predecessor), in the smoothed setting of
Mira-Cult/math `machines/M26/PROOF.md` §3 ("candidate closure and optimum").

For a zero-led canonical word `sz λ = Û ++ [c]` with `c > 0`, put `B = blockB Û c` and
`cand Û c m = Û ++ (c-1) :: B^m`.

* `cut_struct`: every `cand Û c m` is canonical, and they are cofinal below `sz λ`;
* `clip_max`: `clip f i r` is the lexicographically largest word of cost `≤ r` below the stream `f`;
* `greedy`: `C = Û ++ (c-1) :: clip (B^∞) (n+1)` is canonical, `C < sz λ`, and every canonical word below
  `sz λ` of cost `≤ cost (sz λ) + n` is `≤ C`.
-/

namespace PAIndepStair

open PAIndep PAIndep.CNF

/-! ### List lemmas -/

/-- `B^m`. -/
def rp (B : Word) (m : ℕ) : Word := (List.replicate m B).flatten

@[simp] theorem rp_zero (B : Word) : rp B 0 = [] := rfl
theorem rp_succ (B : Word) (m : ℕ) : rp B (m + 1) = B ++ rp B m := by
  simp [rp, List.replicate_succ]

theorem rp_succ' (B : Word) (m : ℕ) : rp B (m + 1) = rp B m ++ B := by
  simp [rp, List.replicate_succ']

theorem lift_rp (B : Word) (m : ℕ) : lift (rp B m) = rp (lift B) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [rp_succ, rp_succ, lift_append, ih]

theorem rp_prefix (B : Word) {m m' : ℕ} (h : m ≤ m') : rp B m <+: rp B m' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih => rw [← Nat.add_assoc, rp_succ']; exact ih.trans (List.prefix_append _ _)

theorem cons_rp_snoc (x : ℕ) (l : Word) (m : ℕ) : x :: rp (l ++ [x]) m = rp (x :: l) m ++ [x] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [rp_succ, rp_succ, List.append_assoc, List.singleton_append, ih]
    simp

theorem takeWhile_append_of_exists {p : ℕ → Bool} {l₁ l₂ : List ℕ} (h : ∃ x ∈ l₁, p x = false) :
    (l₁ ++ l₂).takeWhile p = l₁.takeWhile p := by
  induction l₁ with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : p x = true
    · have h' : ∃ y ∈ xs, p y = false := by
        obtain ⟨y, hy, hpy⟩ := h
        rcases List.mem_cons.1 hy with rfl | hy
        · rw [hx] at hpy; cases hpy
        · exact ⟨y, hy, hpy⟩
      simp [List.takeWhile_cons, hx, ih h']
    · simp [List.takeWhile_cons, hx]

theorem blockB_append {P Q : Word} {c : ℕ} (h : ∃ x ∈ Q, x < c) : blockB (P ++ Q) c = blockB Q c := by
  unfold blockB
  rw [List.reverse_append, takeWhile_append_of_exists]
  obtain ⟨x, hx, hxc⟩ := h
  exact ⟨x, List.mem_reverse.2 hx, by simpa using hxc⟩

theorem takeWhile_snoc_neg {p : ℕ → Bool} {x : ℕ} (hx : p x = false) :
    ∀ l : List ℕ, (l ++ [x]).takeWhile p = l.takeWhile p
  | [] => by simp [List.takeWhile_cons, hx]
  | y :: l => by
      by_cases hy : p y = true
      · simp [List.takeWhile_cons, hy, takeWhile_snoc_neg hx l]
      · simp [List.takeWhile_cons, hy]

theorem blockB_zero_cons (U : Word) {c : ℕ} (hc : 0 < c) : blockB (0 :: U) c = blockB U c := by
  unfold blockB
  rw [List.reverse_cons, takeWhile_snoc_neg (by simp; omega)]

theorem blockB_lift {Q : Word} {q : ℕ} (h : ∃ x ∈ Q, x < q) :
    blockB (0 :: lift Q) (q + 1) = lift (blockB Q q) := by
  obtain ⟨x, hx, hxq⟩ := h
  have hm : x + 1 ∈ lift Q := List.mem_map.2 ⟨x, hx, rfl⟩
  rw [show (0 :: lift Q) = [0] ++ lift Q from rfl,
    blockB_append (P := [0]) (Q := lift Q) ⟨x + 1, hm, by omega⟩]
  unfold blockB
  have hp : (fun y => decide (q + 1 ≤ y)) ∘ (· + 1) = fun y => decide (q ≤ y) := by
    funext y; simp
  rw [lift, ← List.map_reverse, List.takeWhile_map, hp, lift_append, lift, List.map_reverse]
  simp only [lift, List.map_cons, List.map_nil]
  congr 2
  omega

theorem blockB_zero_lift_one (Q : Word) : blockB (0 :: lift Q) 1 = lift Q ++ [0] := by
  unfold blockB
  rw [List.reverse_cons, List.takeWhile_append_of_pos]
  · rw [List.takeWhile_cons_of_neg (by simp)]
    simp
  · intro x hx
    rw [List.mem_reverse] at hx
    simp only [lift, List.mem_map] at hx
    obtain ⟨y, -, rfl⟩ := hx
    simp

/-- If `V < P ++ Q`, then `V` is below every `P ++ Q'`, or `V = P ++ V'` with `V' < Q`. -/
theorem lex_append_cases : ∀ {P V Q : Word}, V < P ++ Q →
    (∀ Q', V < P ++ Q') ∨ ∃ V', V = P ++ V' ∧ V' < Q
  | [], V, Q, h => .inr ⟨V, rfl, h⟩
  | p :: P, [], Q, _ => .inl fun _ => List.nil_lt_cons _ _
  | p :: P, v :: V, Q, h => by
      rw [List.cons_append, List.cons_lt_cons_iff] at h
      rcases h with h | ⟨rfl, h⟩
      · exact .inl fun _ => List.Lex.rel h
      · rcases lex_append_cases h with h' | ⟨V', rfl, h'⟩
        · exact .inl fun Q' => List.Lex.cons (h' Q')
        · exact .inr ⟨V', rfl, h'⟩

/-- Lifted words followed by zero-led words split uniquely. -/
theorem lift_append_inj : ∀ {A A' X X' : Word}, ZL X → ZL X' → lift A ++ X = lift A' ++ X' →
    A = A' ∧ X = X'
  | [], [], _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], a :: A', X, X', hX, _, h => by
      rcases hX with rfl | ⟨t, rfl⟩
      · simp at h
      · simp at h
  | a :: A, [], X, X', _, hX', h => by
      rcases hX' with rfl | ⟨t, rfl⟩
      · simp at h
      · simp at h
  | a :: A, a' :: A', X, X', hX, hX', h => by
      simp only [lift_cons, List.cons_append, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := lift_append_inj hX hX' h.2
      exact ⟨by rw [h1, show a = a' by omega], h2⟩

/-- The leading block of a canonical word: if `sz δ = (0 :: lift A) ++ X` with `X` zero-led, then `X` is
canonical. -/
theorem tail_canonical {δ : CNF} (hδ : NF δ) {A X : Word} (hX : ZL X) (h : sz δ = (0 :: lift A) ++ X) :
    ∃ e γ, NF e ∧ NF γ ∧ ExpLe γ e ∧ sz e = A ∧ sz γ = X := by
  cases δ with
  | zero => simp at h
  | term e n a =>
    rw [sz_term_split] at h
    simp only [List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨h1, h2⟩ := lift_append_inj (zl_sz _) hX h
    exact ⟨e, rest e n a, hδ.exp, hδ.rest, expLe_rest hδ, h1, h2⟩

theorem lt_of_lift_append_lt {A A' X : Word} (hX : ZL X) (h : lift A ++ X < lift A') : A < A' := by
  by_contra hn
  rcases (List.le_iff_lt_or_eq).1 hn with h' | rfl
  · have := lift_append_lt h' (.inl rfl : ZL []) X
    rw [List.append_nil] at this
    exact List.lt_asymm h this
  · exact (List.prefix_append _ X).le h

/-! ### Cut structure and cofinality -/

/-- `cand Û c m = Û ++ (c-1) :: B^m`. -/
def cand (U : Word) (c m : ℕ) : Word := U ++ (c - 1) :: rp (blockB U c) m

theorem cand_prefix (U : Word) (c : ℕ) {m m' : ℕ} (h : m ≤ m') : cand U c m <+: cand U c m' := by
  unfold cand
  exact List.prefix_append_right_inj _ |>.2 (List.cons_prefix_cons.2 ⟨rfl, rp_prefix _ h⟩)

theorem zl_ne_nil_snoc {U : Word} {c : ℕ} (hc : 0 < c) (h : ZL (U ++ [c])) : ∃ t, U = 0 :: t := by
  rcases h with h | ⟨t, ht⟩
  · simp at h
  · cases U with
    | nil => simp at ht; omega
    | cons u U' => simp at ht; exact ⟨U', by rw [ht.1]⟩

theorem iter_cterm_spec (e : CNF) (he : NF e) : ∀ m : ℕ,
    NF ((cterm e)^[m] (term zero 0 zero)) ∧ ExpLe ((cterm e)^[m] (term zero 0 zero)) e ∧
      sz ((cterm e)^[m] (term zero 0 zero)) = rp (0 :: lift (sz e)) m ++ [0]
  | 0 => ⟨.cons .nil .nil trivial, zero_le _, by simp [sz_term]⟩
  | m + 1 => by
      obtain ⟨h1, h2, h3⟩ := iter_cterm_spec e he m
      rw [Function.iterate_succ_apply']
      refine ⟨he.cterm h1 h2, ?_, ?_⟩
      · generalize (cterm e)^[m] (term zero 0 zero) = γ at h2 ⊢
        cases γ with
        | zero => exact .inr rfl
        | term f k b =>
          simp only [cterm]
          split_ifs <;> exact .inr rfl
      · rw [sz_cterm, h3, rp_succ, List.append_assoc]

theorem cut_struct_aux : ∀ (M : ℕ) (lam : CNF), sizeOf lam ≤ M → NF lam → ∀ (U : Word) (c : ℕ),
    sz lam = U ++ [c] → 0 < c →
    (∀ m, ∃ δ, NF δ ∧ sz δ = cand U c m) ∧
    (∀ δ, NF δ → sz δ < sz lam → ∃ m, sz δ < cand U c m) := by
  intro M
  induction M with
  | zero =>
    intro lam hM _ U c h _
    cases lam with
    | zero => simp at h
    | term e n a => simp at hM
  | succ M ih =>
    intro lam hM hlam U c h hc
    cases lam with
    | zero => simp at h
    | term e n a =>
      have hs := CNF.term.sizeOf_spec e n a
      have hr := sizeOf_rest_lt e n a
      rw [sz_term_split] at h
      rcases List.eq_nil_or_concat (sz (rest e n a)) with hγ | ⟨Uγ, x, hγ⟩
      all_goals try simp only [List.concat_eq_append] at hγ
      · -- `λ = ω^e`
        rw [hγ, List.append_nil] at h
        rcases List.eq_nil_or_concat (sz e) with he | ⟨Q, q, he⟩
        all_goals try simp only [List.concat_eq_append] at he
        · rw [he] at h
          rcases U with _ | ⟨u, U⟩
          · simp at h; omega
          · simp at h
        rw [he, lift_append] at h
        simp only [lift_cons, lift_nil] at h
        have hUc : U = 0 :: lift Q ∧ c = q + 1 := by
          have h' : (0 :: lift Q) ++ [q + 1] = U ++ [c] := by simpa using h
          obtain ⟨h1, h2⟩ := List.append_inj' h' rfl
          exact ⟨h1.symm, by simpa using h2.symm⟩
        obtain ⟨rfl, rfl⟩ := hUc
        rcases Nat.eq_zero_or_pos q with rfl | hq
        · -- the last digit of `sz e` is `0`: `e` is a successor
          obtain ⟨ep, hep, hQ⟩ := prefix_closed' hlam.exp he
          have hcand : ∀ m, cand (0 :: lift Q) (0 + 1) m = rp (0 :: lift (sz ep)) (m + 1) ++ [0] := by
            intro m
            unfold cand
            rw [blockB_zero_lift_one, ← hQ, rp_succ, List.append_assoc]
            simp only [Nat.add_sub_cancel, List.cons_append]
            rw [cons_rp_snoc]
          refine ⟨fun m => ?_, fun δ hδ hlt => ?_⟩
          · obtain ⟨h1, -, h3⟩ := iter_cterm_spec ep hep (m + 1)
            exact ⟨_, h1, by rw [h3, hcand]⟩
          · cases δ with
            | zero => exact ⟨0, by rw [hcand]; simp [rp_succ]⟩
            | term eδ nδ aδ =>
              have hlt' := hlt
              rw [sz_term_split, sz_term_split, hγ, List.append_nil] at hlt'
              simp only [List.cons_append, List.cons_lt_cons_iff, lt_self_iff_false, false_or,
                true_and] at hlt'
              have hee : sz eδ < sz e := lt_of_lift_append_lt (zl_sz _) hlt'
              rw [he] at hee
              rcases lex_append_cases hee with h1 | ⟨V', hV', h1⟩
              · refine ⟨0, ?_⟩
                rw [hcand, sz_term_split, ← hQ]
                have := h1 []
                rw [List.append_nil] at this
                simp only [rp_succ, rp_zero, List.append_nil, List.cons_append, List.cons_lt_cons_iff,
                  lt_self_iff_false, false_or, true_and]
                exact lift_append_lt this (zl_sz _) _
              · rcases V' with _ | ⟨v, V'⟩
                · -- `sz eδ = Q`, so `eδ = ep`
                  rw [List.append_nil, hQ] at hV'
                  have hep' : eδ = ep := sz_injective hδ.exp hep hV'
                  subst hep'
                  refine ⟨nδ + 1, ?_⟩
                  have hr2 : rp (0 :: lift (sz eδ)) (nδ + 1 + 1) ++ [0] =
                      (List.replicate (nδ + 1) (0 :: lift (sz eδ))).flatten ++
                        ((0 :: lift (sz eδ)) ++ [0]) := by
                    rw [rp_succ', List.append_assoc]; rfl
                  rw [hcand, sz_term, hr2]
                  refine List.append_left_lt ?_
                  cases aδ with
                  | zero => exact List.nil_lt_cons _ _
                  | term f k b =>
                    rw [sz_term']
                    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append,
                      List.cons_lt_cons_iff, lt_self_iff_false, false_or, true_and]
                    exact lift_append_lt (sz_lt hδ.tail.exp hδ.expLt) (zl_rep_append _ k (zl_sz b)) _
                · rw [List.cons_lt_cons_iff] at h1
                  rcases h1 with h1 | ⟨-, h1⟩
                  · omega
                  · exact absurd h1 (List.not_lt_nil (α := ℕ) _)
        · -- the last digit of `sz e` is positive: lift the statement for `e`
          obtain ⟨t, hQt⟩ := zl_ne_nil_snoc hq (he ▸ zl_sz e)
          have hex : ∃ x ∈ Q, x < q := ⟨0, by rw [hQt]; simp, hq⟩
          obtain ⟨ih1, ih2⟩ := ih e (by omega) hlam.exp Q q he hq
          have hcand : ∀ m, cand (0 :: lift Q) (q + 1) m = 0 :: lift (cand Q q m) := by
            intro m
            unfold cand
            rw [blockB_lift hex, ← lift_rp]
            simp only [lift_append, lift_cons, List.cons_append, Nat.add_sub_cancel]
            congr 3
            omega
          refine ⟨fun m => ?_, fun δ hδ hlt => ?_⟩
          · obtain ⟨em, hem, hemq⟩ := ih1 m
            exact ⟨term em 0 zero, .cons hem .nil trivial, by rw [hcand, sz_term, hemq]; simp⟩
          · cases δ with
            | zero => exact ⟨0, by rw [hcand]; exact List.nil_lt_cons _ _⟩
            | term eδ nδ aδ =>
              have hlt' := hlt
              rw [sz_term_split, sz_term_split, hγ, List.append_nil] at hlt'
              simp only [List.cons_append, List.cons_lt_cons_iff, lt_self_iff_false, false_or,
                true_and] at hlt'
              have hee : sz eδ < sz e := lt_of_lift_append_lt (zl_sz _) hlt'
              obtain ⟨m, hm⟩ := ih2 eδ hδ.exp hee
              refine ⟨m, ?_⟩
              rw [hcand, sz_term_split]
              simp only [List.cons_append, List.cons_lt_cons_iff, lt_self_iff_false, false_or, true_and]
              have := lift_append_lt hm (zl_sz (rest eδ nδ aδ)) []
              rwa [List.append_nil] at this
      · -- the last term is not alone: the statement for the tail
        rw [hγ] at h
        have hU : U = (0 :: lift (sz e)) ++ Uγ ∧ c = x := by
          have h' : ((0 :: lift (sz e)) ++ Uγ) ++ [x] = U ++ [c] := by simpa using h
          obtain ⟨h1, h2⟩ := List.append_inj' h' rfl
          exact ⟨h1.symm, by simpa using h2.symm⟩
        obtain ⟨rfl, rfl⟩ := hU
        obtain ⟨t, hUt⟩ := zl_ne_nil_snoc hc (hγ ▸ zl_sz (rest e n a))
        have hex : ∃ y ∈ Uγ, y < c := ⟨0, by rw [hUt]; simp, hc⟩
        obtain ⟨ih1, ih2⟩ := ih (rest e n a) (by omega) hlam.rest Uγ c hγ hc
        have hcand : ∀ m, cand ((0 :: lift (sz e)) ++ Uγ) c m = (0 :: lift (sz e)) ++ cand Uγ c m := by
          intro m; unfold cand; rw [blockB_append hex]; simp
        refine ⟨fun m => ?_, fun δ hδ hlt => ?_⟩
        · obtain ⟨γm, hγm, hγmq⟩ := ih1 m
          have hlt : lt γm (rest e n a) := by
            refine lt_of_sz_lt hγm hlam.rest ?_
            rw [hγmq, hγ]; unfold cand
            exact List.append_left_lt (List.Lex.rel (by omega))
          exact ⟨cterm e γm, hlam.exp.cterm hγm ((expLe_rest hlam).of_le (.inl hlt)),
            by rw [sz_cterm, hγmq, hcand]⟩
        · rw [sz_term_split, hγ] at hlt
          rcases lex_append_cases hlt with h1 | ⟨V', hV', h1⟩
          · exact ⟨0, by rw [hcand]; exact h1 _⟩
          · have hV'zl : ZL V' := by
              rcases V' with _ | ⟨v, V''⟩
              · exact .inl rfl
              · refine .inr ⟨V'', ?_⟩
                rw [hUt] at h1
                simp only [List.cons_append, List.cons_lt_cons_iff] at h1
                rcases h1 with h1 | ⟨h1, -⟩
                · omega
                · rw [h1]
            obtain ⟨e', γ', -, hγ', -, he', hγ'q⟩ := tail_canonical hδ hV'zl hV'
            obtain ⟨m, hm⟩ := ih2 γ' hγ' (by rw [hγ'q, hγ]; exact h1)
            refine ⟨m, ?_⟩
            rw [hcand, hV', ← hγ'q]
            exact List.append_left_lt hm

/-- **Cut structure and cofinality** (our analogue of Kapila, Lemma 6.10). -/
theorem cut_struct {lam : CNF} (hlam : NF lam) {U : Word} {c : ℕ} (h : sz lam = U ++ [c]) (hc : 0 < c) :
    (∀ m, ∃ δ, NF δ ∧ sz δ = cand U c m) ∧
    (∀ δ, NF δ → sz δ < sz lam → ∃ m, sz δ < cand U c m) :=
  cut_struct_aux _ lam le_rfl hlam U c h hc

end PAIndepStair
