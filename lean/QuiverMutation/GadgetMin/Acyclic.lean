import QuiverMutation.GadgetMin.Markov

/-!
# Acyclic three-vertex blocks (milestone GM6)

`docs/size-reduction/GADGET-MIN.md`, §4 (replaces Lemmas 6–7 of the external proof).

* `Src e k`, `Snk e k` (vertex `k` is a source / sink of the block `e`), `src_or_snk` (a move with
  `corr = 0` is at a source or a sink), and the adjacency rules `adj_src`, `nonadj_src`.
* **`energy`** (Lemma 4.3): along a closed walk all of whose moves are at sources of a connected
  block with fixed even weights, the f-row vanishes at every mutated vertex (so the shift is `0`).
* `src_prop`: the type (source) of consecutive moves is constant (Lemma 4.2), given that two
  non-adjacent consecutive letters are never followed by the first one again.
* **`IsGadget.acyclic_zero`**: a cyclically reduced gadget walk from an acyclic connected block has
  shift `0`, given the result for shorter words (used to delete factors `x y x` of the two leaves of a
  path).
-/

namespace GadgetMin

open QuiverMutation Tang Matrix

/-! ### Sources and sinks of `e` -/

/-- Vertex `k` is a source: `P_{k,k+1} = e_{k+2} ≥ 0` and `P_{k,k+2} = −e_{k+1} ≥ 0`. -/
def Src (e : Fin 3 → ℤ) (k : Fin 3) : Prop := 0 ≤ e (k + 2) ∧ e (k + 1) ≤ 0

/-- Vertex `k` is a sink. -/
def Snk (e : Fin 3 → ℤ) (k : Fin 3) : Prop := e (k + 2) ≤ 0 ∧ 0 ≤ e (k + 1)

/-- `k ≠ l` are adjacent: the edge `e_{2(k+l)} = e_{−k−l}` between them is nonzero. -/
def Adj (e : Fin 3 → ℤ) (k l : Fin 3) : Prop := k ≠ l ∧ e (2 * (k + l)) ≠ 0

lemma src_or_snk {e : Fin 3 → ℤ} {k : Fin 3} (h : corr (e (k + 1)) (e (k + 2)) = 0) :
    Src e k ∨ Snk e k := by
  by_contra hh
  simp only [Src, Snk, not_or, not_and_or, not_le] at hh
  obtain ⟨h1, h2⟩ := hh
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · linarith
  · rw [corr_nn h2 h1] at h; nlinarith [mul_pos_of_neg_of_neg h2 h1]
  · rw [corr_pp h1 h2] at h; nlinarith [mul_pos h1 h2]
  · linarith

lemma emut_of_corr {e : Fin 3 → ℤ} {k : Fin 3} (h0 : corr (e (k + 1)) (e (k + 2)) = 0) :
    emut k e = fun j => if j = k then e k else -e j := by
  funext j; simp only [emut, h0, sub_zero]

lemma corr_zero_of_src {e : Fin 3 → ℤ} {k : Fin 3} (h : Src e k) :
    corr (e (k + 1)) (e (k + 2)) = 0 :=
  corr_mixed (fun h' => by linarith [h.2, h'.1]) (fun h' => by linarith [h.1, h'.2])

lemma corr_zero_of_snk {e : Fin 3 → ℤ} {k : Fin 3} (h : Snk e k) :
    corr (e (k + 1)) (e (k + 2)) = 0 :=
  corr_mixed (fun h' => by linarith [h.1, h'.2]) (fun h' => by linarith [h.2, h'.1])

/-- The adjacency rule (Lemma 4.1): after a source move at `k`, an adjacent vertex that is a source or
a sink is a source. -/
lemma adj_src {e : Fin 3 → ℤ} {k l : Fin 3} (hS : Src e k) (hadj : Adj e k l)
    (hl : Src (emut k e) l ∨ Snk (emut k e) l) : Src (emut k e) l := by
  rw [emut_of_corr (corr_zero_of_src hS)] at hl ⊢
  unfold Src Snk Adj at *
  rcases fin3_cases k with rfl | rfl | rfl <;> rcases fin3_cases l with rfl | rfl | rfl <;>
    simp at hS hadj hl ⊢ <;> omega

/-- Moves at a non-adjacent vertex do not change the type. -/
lemma nonadj_src {e : Fin 3 → ℤ} {k l : Fin 3} (h0 : corr (e (k + 1)) (e (k + 2)) = 0) (hl : l ≠ k)
    (hna : ¬ Adj e k l) : Src (emut k e) l ↔ Src e l := by
  rw [emut_of_corr h0]
  unfold Src Adj at *
  rcases fin3_cases k with rfl | rfl | rfl <;> rcases fin3_cases l with rfl | rfl | rfl <;>
    simp at hl hna ⊢ <;> omega

/-- A source that is also a sink has no edges. -/
lemma src_snk {e : Fin 3 → ℤ} {k : Fin 3} (h1 : Src e k) (h2 : Snk e k) :
    e (k + 1) = 0 ∧ e (k + 2) = 0 := by
  unfold Src Snk at *; constructor <;> omega

lemma src_neg {e : Fin 3 → ℤ} {k : Fin 3} : Src (-e) k ↔ Snk e k := by
  simp only [Src, Snk, Pi.neg_apply]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-! ### The energy argument -/

section Energy

variable {B : Matrix (Idx 3) (Idx 3) ℤ}

lemma corr_nonneg_right {x y : ℤ} (hy : 0 ≤ y) : corr x y = pos x * y := by
  rw [corr, pos_of_nonneg hy, pos_of_nonpos (neg_nonpos.2 hy)]; ring

/-- The sum of the f-row. -/
def Sq (B : Matrix (Idx 3) (Idx 3) ℤ) : ℤ := qv B 0 0 + qv B 0 1 + qv B 0 2

lemma qv_src (hB : GIsSkew B) {k : Fin 3} (hS : Src (ev B) k) (j : Fin 3) :
    qv (gmutate (.inl k) B) 0 j =
      if j = k then -qv B 0 k
      else if j = k + 1 then qv B 0 j + pos (qv B 0 k) * ev B (k + 2)
      else qv B 0 j + pos (qv B 0 k) * (-ev B (k + 1)) := by
  rw [qv_gmutate hB, corr_nonneg_right hS.1, corr_nonneg_right (neg_nonneg.2 hS.2)]

lemma Sq_src (hB : GIsSkew B) {k : Fin 3} (hS : Src (ev B) k) :
    Sq (gmutate (.inl k) B) =
      Sq B - 2 * qv B 0 k + pos (qv B 0 k) * (ev B (k + 2) - ev B (k + 1)) := by
  unfold Sq
  rw [qv_src hB hS, qv_src hB hS, qv_src hB hS]
  rcases fin3_cases k with rfl | rfl | rfl <;> simp <;> ring

lemma Sq_add_sh (B : Matrix (Idx 3) (Idx 3) ℤ) (c : ℤ) : Sq (B + c • sh01 3) = Sq B := by
  simp only [Sq, qv_add_sh]

lemma pos_cases (x : ℤ) : (0 ≤ x ∧ pos x = x) ∨ (x < 0 ∧ pos x = 0) := by
  rcases le_or_gt 0 x with h | h
  · exact Or.inl ⟨h, pos_of_nonneg h⟩
  · exact Or.inr ⟨h, pos_of_nonpos h.le⟩

variable {G : Matrix (Idx 3) (Idx 3) ℤ} {w : List (Fin 3)} {δ : ℤ}

lemma exists_centre {e : Fin 3 → ℤ} (hc : Conn e) : ∃ c : Fin 3, e (c + 1) ≠ 0 ∧ e (c + 2) ≠ 0 := by
  rcases hc with ⟨h0, h1⟩ | ⟨h1, h2⟩ | ⟨h0, h2⟩
  · exact ⟨2, h0, h1⟩
  · exact ⟨0, h1, h2⟩
  · exact ⟨1, h2, h0⟩

lemma conn_vertex {e : Fin 3 → ℤ} (hc : Conn e) (k : Fin 3) : e (k + 1) ≠ 0 ∨ e (k + 2) ≠ 0 := by
  rcases hc with ⟨h0, h1⟩ | ⟨h1, h2⟩ | ⟨h0, h2⟩ <;> rcases fin3_cases k with rfl | rfl | rfl <;>
    simp_all

/-- **The energy argument** (Lemma 4.3). -/
theorem energy (h : IsGadget 3 G w δ) (hw : 0 < w.length)
    (hsrc : ∀ t, Src (ev (sseq G (kseq w hw) t)) (kseq w hw t))
    (habs : ∀ t j, |ev (sseq G (kseq w hw) t) j| = |ev G j|) (hconn : Conn (ev G)) :
    ∀ t, qv (sseq G (kseq w hw) t) 0 (kseq w hw t) = 0 := by
  set kk := kseq w hw with hkk
  have hsk : ∀ t, GIsSkew (sseq G kk t) := skew_sseq h.1 kk
  have hE : EvenE (ev G) := evenE_ev h.2.1
  -- the degree of the mutated source
  have hdeg : ∀ t, |ev G (kk t + 2)| + |ev G (kk t + 1)| =
      ev (sseq G kk t) (kk t + 2) - ev (sseq G kk t) (kk t + 1) := by
    intro t
    rw [← habs t, ← habs t, abs_of_nonneg (hsrc t).1, abs_of_nonpos (hsrc t).2]; ring
  have habs2 : ∀ j, ev G j ≠ 0 → 2 ≤ |ev G j| := by
    intro j hj
    have := abs_pos.2 hj
    obtain ⟨r, hr⟩ := hE j
    rw [hr] at this ⊢
    rcases abs_cases (r + r) with ⟨e1, _⟩ | ⟨e1, _⟩ <;> omega
  have hd2 : ∀ t, 2 ≤ ev (sseq G kk t) (kk t + 2) - ev (sseq G kk t) (kk t + 1) := by
    intro t
    rw [← hdeg t]
    rcases conn_vertex hconn (kk t) with hv | hv
    · linarith [habs2 _ hv, abs_nonneg (ev G (kk t + 2))]
    · linarith [habs2 _ hv, abs_nonneg (ev G (kk t + 1))]
  -- stage 1: the sum of the f-row
  have hS := seq_mono_const (fun t => Sq (sseq G kk t)) hw
    (pot_per hw h Sq (fun B => Sq_add_sh B δ)) (by
      intro t
      simp only [sseq_succ, Sq_src (hsk t) (hsrc t)]
      have := hd2 t
      rcases pos_cases (qv (sseq G kk t) 0 (kk t)) with ⟨hx, hp⟩ | ⟨hx, hp⟩ <;> rw [hp] <;> nlinarith)
  have hstep : ∀ t, 0 ≤ qv (sseq G kk t) 0 (kk t) ∧ (qv (sseq G kk t) 0 (kk t) = 0 ∨
      ev (sseq G kk t) (kk t + 2) - ev (sseq G kk t) (kk t + 1) = 2) := by
    intro t
    have e := hS t
    simp only [sseq_succ, Sq_src (hsk t) (hsrc t)] at e
    have := hd2 t
    rcases pos_cases (qv (sseq G kk t) 0 (kk t)) with ⟨hx, hp⟩ | ⟨hx, hp⟩ <;> rw [hp] at e
    · refine ⟨hx, ?_⟩
      have : qv (sseq G kk t) 0 (kk t) *
          (ev (sseq G kk t) (kk t + 2) - ev (sseq G kk t) (kk t + 1) - 2) = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact Or.inl h'
      · exact Or.inr (by linarith)
    · exfalso; linarith
  -- stage 2: the f-row at a centre
  obtain ⟨c, hc1, hc2⟩ := exists_centre hconn
  have hcpos : ∀ t, kk t ≠ c → 0 < (if c = kk t + 1 then ev (sseq G kk t) (kk t + 2)
      else -ev (sseq G kk t) (kk t + 1)) := by
    intro t hne
    rcases fin3_other hne.symm with hc | hc
    · rw [if_pos hc]
      have h1 : ev G (kk t + 2) ≠ 0 := by
        rw [show kk t + 2 = c + 1 by rw [hc]; rcases fin3_cases (kk t) with e | e | e <;> rw [e] <;> rfl]
        exact hc1
      have := habs t (kk t + 2)
      have hp := (hsrc t).1
      rcases lt_or_eq_of_le hp with hp | hp
      · exact hp
      · exfalso; rw [← hp, abs_zero] at this; exact h1 (abs_eq_zero.1 this.symm)
    · have hc' : c ≠ kk t + 1 := by
        rw [hc]; rcases fin3_cases (kk t) with e | e | e <;> rw [e] <;> decide
      rw [if_neg hc']
      have h1 : ev G (kk t + 1) ≠ 0 := by
        rw [show kk t + 1 = c + 2 by rw [hc]; rcases fin3_cases (kk t) with e | e | e <;> rw [e] <;> rfl]
        exact hc2
      have := habs t (kk t + 1)
      have hp := (hsrc t).2
      rcases lt_or_eq_of_le hp with hp | hp
      · linarith
      · exfalso; rw [hp, abs_zero] at this; exact h1 (abs_eq_zero.1 this.symm)
  have hcen : ∀ t, kk t = c → qv (sseq G kk t) 0 (kk t) = 0 := by
    intro t hk
    rcases (hstep t).2 with h' | h'
    · exact h'
    · exfalso
      have := hdeg t
      rw [h', hk] at this
      linarith [habs2 _ hc1, habs2 _ hc2]
  have hC := seq_mono_const (fun t => qv (sseq G kk t) 0 c) hw
    (pot_per hw h (fun B => qv B 0 c) (fun B => by simp only [qv_add_sh])) (by
      intro t
      simp only [sseq_succ, qv_src (hsk t) (hsrc t)]
      by_cases hk : c = kk t
      · rw [if_pos hk]
        have h0 := hcen t hk.symm
        rw [← hk] at h0 ⊢
        rw [h0, neg_zero]
      · rw [if_neg hk]
        have hp := hcpos t (Ne.symm hk)
        have hx := (hstep t).1
        rcases pos_cases (qv (sseq G kk t) 0 (kk t)) with ⟨_, e⟩ | ⟨h', _⟩
        · rw [e]
          split_ifs with h1
          · rw [if_pos h1] at hp; nlinarith
          · rw [if_neg h1] at hp; nlinarith
        · exfalso; linarith)
  intro t
  by_cases hk : kk t = c
  · exact hcen t hk
  · have e := hC t
    simp only [sseq_succ, qv_src (hsk t) (hsrc t), if_neg (Ne.symm hk)] at e
    have hp := hcpos t hk
    have hx := (hstep t).1
    rcases pos_cases (qv (sseq G kk t) 0 (kk t)) with ⟨_, e2⟩ | ⟨h', _⟩
    · rw [e2] at e
      split_ifs at e with h1
      · rw [if_pos h1] at hp
        have : qv (sseq G kk t) 0 (kk t) * ev (sseq G kk t) (kk t + 2) = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right hp.ne'
      · rw [if_neg h1] at hp
        have : qv (sseq G kk t) 0 (kk t) * -ev (sseq G kk t) (kk t + 1) = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right hp.ne'
    · exfalso; linarith

end Energy

/-! ### More rules -/

lemma adj_symm {e : Fin 3 → ℤ} {k l : Fin 3} (h : Adj e k l) : Adj e l k :=
  ⟨h.1.symm, by rw [add_comm]; exact h.2⟩

lemma adj_snk {e : Fin 3 → ℤ} {k l : Fin 3} (hS : Snk e k) (hadj : Adj e k l)
    (hl : Src (emut k e) l ∨ Snk (emut k e) l) : Snk (emut k e) l := by
  rw [emut_of_corr (corr_zero_of_snk hS)] at hl ⊢
  unfold Src Snk Adj at *
  rcases fin3_cases k with rfl | rfl | rfl <;> rcases fin3_cases l with rfl | rfl | rfl <;>
    simp at hS hadj hl ⊢ <;> omega

lemma nonadj_snk {e : Fin 3 → ℤ} {k l : Fin 3} (h0 : corr (e (k + 1)) (e (k + 2)) = 0) (hl : l ≠ k)
    (hna : ¬ Adj e k l) : Snk (emut k e) l ↔ Snk e l := by
  rw [emut_of_corr h0]
  unfold Snk Adj at *
  rcases fin3_cases k with rfl | rfl | rfl <;> rcases fin3_cases l with rfl | rfl | rfl <;>
    simp at hl hna ⊢ <;> omega

/-- In a connected block, the vertex opposite a non-adjacent pair is adjacent to both. -/
lemma adj_third {e : Fin 3 → ℤ} (hc : Conn e) {j k l : Fin 3} (hkl : l ≠ k) (hna : ¬ Adj e k l)
    (hjk : j ≠ k) (hjl : j ≠ l) : Adj e j k ∧ Adj e j l := by
  unfold Conn Adj at *
  rcases fin3_cases j with rfl | rfl | rfl <;> rcases fin3_cases k with rfl | rfl | rfl <;>
    rcases fin3_cases l with rfl | rfl | rfl <;> simp at hkl hna hjk hjl ⊢ <;> omega

lemma adj_not_iso {e : Fin 3 → ℤ} {j k : Fin 3} (hadj : Adj e j k) :
    ¬ (e (k + 1) = 0 ∧ e (k + 2) = 0) := by
  unfold Adj at hadj
  rcases fin3_cases j with rfl | rfl | rfl <;> rcases fin3_cases k with rfl | rfl | rfl <;>
    simp at hadj ⊢ <;> omega

lemma leaf_src_or_snk {e : Fin 3 → ℤ} {k l : Fin 3} (hkl : l ≠ k) (hna : ¬ Adj e k l) :
    Src e l ∨ Snk e l := by
  unfold Src Snk Adj at *
  rcases fin3_cases k with rfl | rfl | rfl <;> rcases fin3_cases l with rfl | rfl | rfl <;>
    simp at hkl hna ⊢ <;> omega

lemma ne_zero_congr {e e' : Fin 3 → ℤ} (h : ∀ j, |e j| = |e' j|) (j : Fin 3) :
    e j ≠ 0 ↔ e' j ≠ 0 := by
  rw [← abs_pos, ← abs_pos (a := e' j), h j]

lemma adj_congr {e e' : Fin 3 → ℤ} (h : ∀ j, |e j| = |e' j|) (k l : Fin 3) :
    Adj e k l ↔ Adj e' k l := by
  simp only [Adj, ne_zero_congr h]

lemma conn_congr {e e' : Fin 3 → ℤ} (h : ∀ j, |e j| = |e' j|) : Conn e ↔ Conn e' := by
  simp only [Conn, ne_zero_congr h]

/-- The active entry of a non-adjacent pair is `0`. -/
lemma entry_of_nonadj {B : Matrix (Idx 3) (Idx 3) ℤ} (hB : GIsSkew B) {k l : Fin 3} (hkl : l ≠ k)
    (hna : ¬ Adj (ev B) k l) : B (.inl k) (.inl l) = 0 := by
  unfold Adj at hna
  rcases fin3_other hkl with rfl | rfl
  · rw [act_succ (B := B) k]
    by_contra h'
    exact hna ⟨hkl.symm, by
      rw [show 2 * (k + (k + 1)) = k + 2 by rcases fin3_cases k with rfl | rfl | rfl <;> rfl]
      exact h'⟩
  · rw [act_succ2 hB]
    by_contra h'
    exact hna ⟨hkl.symm, by
      rw [show 2 * (k + (k + 2)) = k + 1 by rcases fin3_cases k with rfl | rfl | rfl <;> rfl]
      exact fun h0 => h' (by rw [h0, neg_zero])⟩

/-! ### Deleting a factor `x y x` of two non-adjacent letters -/

section Shorten

variable {G : Matrix (Idx 3) (Idx 3) ℤ} {w : List (Fin 3)} {δ : ℤ}

lemma gmutate_xyx {B : Matrix (Idx 3) (Idx 3) ℤ} {a b : Fin 3} (hab : a ≠ b)
    (h1 : B (.inl a) (.inl b) = 0) (h2 : B (.inl b) (.inl a) = 0) :
    gmutate (.inl a) (gmutate (.inl b) (gmutate (.inl a) B)) = gmutate (.inl b) B := by
  rw [gmutate_comm (fun e => hab (Sum.inl_injective e)) h1 h2, gmutate_gmutate]

theorem IsGadget.shorten_aba (h : IsGadget 3 G w δ) (hw : 0 < w.length) (h3 : 3 ≤ w.length)
    (t : ℕ) (hab : kseq w hw t = kseq w hw (t + 2)) (hne : kseq w hw t ≠ kseq w hw (t + 1))
    (hz : sseq G (kseq w hw) (t % w.length) (.inl (kseq w hw t)) (.inl (kseq w hw (t + 1))) = 0) :
    ∃ (G' : Matrix (Idx 3) (Idx 3) ℤ) (w' : List (Fin 3)), w'.length + 2 = w.length ∧
      IsGadget 3 G' w' δ := by
  have hrL : t % w.length ≤ w.length := (Nat.mod_lt _ hw).le
  have hrot : IsGadget 3 (sseq G (kseq w hw) (t % w.length)) (w.rotate (t % w.length)) δ := by
    rw [List.rotate_eq_drop_append_take hrL, sseq_le hw G hrL]
    exact (show IsGadget 3 G (w.take (t % w.length) ++ w.drop (t % w.length)) δ by
      rw [List.take_append_drop]; exact h).rotate
  have hlen : (w.rotate (t % w.length)).length = w.length := List.length_rotate _ _
  have hget : ∀ i (hi : i < (w.rotate (t % w.length)).length),
      (w.rotate (t % w.length))[i] = kseq w hw (t + i) := by
    intro i hi
    rw [List.getElem_rotate]
    simp only [kseq, List.get_eq_getElem]
    congr 1
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_comm]
  obtain ⟨x0, x1, x2, rest, hx⟩ :
      ∃ x0 x1 x2 rest, w.rotate (t % w.length) = x0 :: x1 :: x2 :: rest := by
    match hm : w.rotate (t % w.length) with
    | x0 :: x1 :: x2 :: rest => exact ⟨x0, x1, x2, rest, rfl⟩
    | [] => rw [hm] at hlen; simp at hlen; omega
    | [_] => rw [hm] at hlen; simp at hlen; omega
    | [_, _] => rw [hm] at hlen; simp at hlen; omega
  have e0 : x0 = kseq w hw t := by
    have := hget 0 (by omega); simp only [hx, List.getElem_cons_zero, add_zero] at this; exact this
  have e1 : x1 = kseq w hw (t + 1) := by
    have := hget 1 (by omega)
    simp only [hx, List.getElem_cons_succ, List.getElem_cons_zero] at this
    exact this
  have e2 : x2 = kseq w hw t := by
    have := hget 2 (by omega)
    simp only [hx, List.getElem_cons_succ, List.getElem_cons_zero] at this
    rw [this, hab]
  have hBs : GIsSkew (sseq G (kseq w hw) (t % w.length)) := skew_sseq h.1 _ _
  have hz1 : sseq G (kseq w hw) (t % w.length) (.inl x0) (.inl x1) = 0 := by rw [e0, e1]; exact hz
  have hz2 : sseq G (kseq w hw) (t % w.length) (.inl x1) (.inl x0) = 0 := by
    rw [hBs (.inl x0) (.inl x1), hz1, neg_zero]
  refine ⟨sseq G (kseq w hw) (t % w.length), x1 :: rest, ?_, ?_⟩
  · have := congrArg List.length hx
    simp only [List.length_rotate, List.length_cons] at this
    rw [List.length_cons]; omega
  · refine ⟨hBs, even_sseq h.2.1 _ _, ?_⟩
    have h3' := hrot.2.2
    rw [hx, e2, ← e0] at h3'
    simp only [List.map_cons, gmutateSeq_cons] at h3' ⊢
    rw [gmutate_xyx (by rw [e0, e1]; exact hne) hz1 hz2] at h3'
    exact h3'

end Shorten

/-! ### The acyclic case -/

section AcyclicCase

variable {G : Matrix (Idx 3) (Idx 3) ℤ} {w : List (Fin 3)} {δ : ℤ}

lemma ev_neg (B : Matrix (Idx 3) (Idx 3) ℤ) : ev (-B) = -ev B := by funext j; simp [ev]

lemma qv_neg (B : Matrix (Idx 3) (Idx 3) ℤ) (r : Fin 2) : qv (-B) r = -qv B r := by
  funext j; simp [qv]

lemma sseq_neg (kk : ℕ → Fin 3) (t : ℕ) : sseq (-G) kk t = -sseq G kk t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [sseq_succ, sseq_succ, ih, gmutate_neg]

/-- Type propagation (Lemma 4.2), for a type `Ty` with the adjacency rules. -/
lemma type_prop (Ty Ty' : (Fin 3 → ℤ) → Fin 3 → Prop)
    (r_adj : ∀ {e k l}, Ty e k → Adj e k l → (Src (emut k e) l ∨ Snk (emut k e) l) → Ty (emut k e) l)
    (r_adj' : ∀ {e k l}, Ty' e k → Adj e k l → (Src (emut k e) l ∨ Snk (emut k e) l) →
      Ty' (emut k e) l)
    (r_na : ∀ {e : Fin 3 → ℤ} {k l : Fin 3}, corr (e (k + 1)) (e (k + 2)) = 0 → l ≠ k →
      ¬ Adj e k l → (Ty (emut k e) l ↔ Ty e l))
    (r_both : ∀ {e k}, Ty e k → Ty' e k → e (k + 1) = 0 ∧ e (k + 2) = 0)
    (r_or : ∀ {e k}, (Src e k ∨ Snk e k) → (Ty e k ∨ Ty' e k))
    (h : IsGadget 3 G w δ) (hw : 0 < w.length) (hred : ∀ t, kseq w hw t ≠ kseq w hw (t + 1))
    (hcorr : ∀ t, corr (ev (sseq G (kseq w hw) t) (kseq w hw t + 1))
      (ev (sseq G (kseq w hw) t) (kseq w hw t + 2)) = 0)
    (hadjc : ∀ t k l, Adj (ev (sseq G (kseq w hw) t)) k l ↔ Adj (ev G) k l)
    (hconnt : ∀ t, Conn (ev (sseq G (kseq w hw) t)))
    (hnoaba : ∀ t, ¬ Adj (ev G) (kseq w hw (t + 1)) (kseq w hw (t + 2)) →
      kseq w hw t ≠ kseq w hw (t + 2)) (t : ℕ)
    (hT : Ty (ev (sseq G (kseq w hw) (t + 1))) (kseq w hw (t + 1))) :
    Ty (ev (sseq G (kseq w hw) (t + 2))) (kseq w hw (t + 2)) := by
  set kk := kseq w hw with hkk
  have hev : ∀ s, ev (sseq G kk (s + 1)) = emut (kk s) (ev (sseq G kk s)) :=
    fun s => ev_sseq_succ h.1 kk s
  have hss : ∀ s, Src (ev (sseq G kk s)) (kk s) ∨ Snk (ev (sseq G kk s)) (kk s) :=
    fun s => src_or_snk (hcorr s)
  have hlk : kk (t + 2) ≠ kk (t + 1) := (hred (t + 1)).symm
  have hl2 := hss (t + 2)
  rw [show t + 2 = t + 1 + 1 from rfl, hev (t + 1)] at hl2 ⊢
  by_cases hadj : Adj (ev (sseq G kk (t + 1))) (kk (t + 1)) (kk (t + 1 + 1))
  · exact r_adj hT hadj hl2
  · rw [r_na (hcorr (t + 1)) hlk hadj]
    have hjk : kk t ≠ kk (t + 1) := hred t
    have hjl : kk t ≠ kk (t + 1 + 1) := hnoaba t (by rw [← hadjc (t + 1)]; exact hadj)
    have hnaA : ¬ Adj (ev (sseq G kk t)) (kk (t + 1)) (kk (t + 1 + 1)) := by
      rw [hadjc t, ← hadjc (t + 1)]; exact hadj
    obtain ⟨hA1, hA2⟩ := adj_third (hconnt t) hlk hnaA hjk hjl
    have hk1 := hss (t + 1)
    rw [hev t] at hk1 hT
    have hTA : Ty (ev (sseq G kk t)) (kk t) := by
      rcases r_or (hss t) with hA | hA
      · exact hA
      · exfalso
        have h2 := r_adj' hA hA1 hk1
        have hB1 : Adj (ev (sseq G kk (t + 1))) (kk t) (kk (t + 1)) := by
          rw [hadjc (t + 1), ← hadjc t]; exact hA1
        rw [hev t] at hB1
        exact adj_not_iso hB1 (r_both hT h2)
    have hleaf := leaf_src_or_snk hlk hadj
    rw [hev t] at hleaf
    have := r_adj hTA hA2 hleaf
    rw [hev t]
    exact this

/-- **A cyclically reduced gadget walk from an acyclic connected block has shift `0`.** -/
theorem IsGadget.acyclic_zero (h : IsGadget 3 G w δ) (hw : 0 < w.length) (h3 : 3 ≤ w.length)
    (hred : ∀ t, kseq w hw t ≠ kseq w hw (t + 1)) (hconn : Conn (ev G)) (hnc : ¬ Cyc (ev G))
    (IH : ∀ (G' : Matrix (Idx 3) (Idx 3) ℤ) (w' : List (Fin 3)), w'.length < w.length →
      IsGadget 3 G' w' δ → δ = 0) : δ = 0 := by
  set kk := kseq w hw with hkk
  have hsk : ∀ t, GIsSkew (sseq G kk t) := skew_sseq h.1 kk
  have hpres := walk_H_pres h hw hred
  have hinv : ∀ t, ¬ Cyc (ev (sseq G kk t)) ∧ ∀ j, |ev (sseq G kk t) j| = |ev G j| := by
    intro t
    induction t with
    | zero => exact ⟨hnc, fun _ => rfl⟩
    | succ t ih =>
      have h0 := acyc_pres ih.1 (hpres t)
      rw [ev_sseq_succ h.1]
      exact ⟨not_cyc_emut_of_corr h0, fun j => by rw [abs_emut_of_corr h0, ih.2]⟩
  have hcorr : ∀ t, corr (ev (sseq G kk t) (kk t + 1)) (ev (sseq G kk t) (kk t + 2)) = 0 :=
    fun t => acyc_pres (hinv t).1 (hpres t)
  have hadjc : ∀ t k l, Adj (ev (sseq G kk t)) k l ↔ Adj (ev G) k l :=
    fun t => adj_congr (hinv t).2
  have hconnt : ∀ t, Conn (ev (sseq G kk t)) := fun t => (conn_congr (hinv t).2).2 hconn
  by_cases haba : ∃ t, kk t = kk (t + 2) ∧ ¬ Adj (ev G) (kk t) (kk (t + 1))
  · obtain ⟨t, hab, hna⟩ := haba
    have hz := entry_of_nonadj (hsk (t % w.length)) (hred t).symm (by rw [hadjc]; exact hna)
    obtain ⟨G', w', hlen, h'⟩ := h.shorten_aba hw h3 t hab (hred t) hz
    exact IH G' w' (by omega) h'
  push Not at haba
  have hnoaba : ∀ t, ¬ Adj (ev G) (kk (t + 1)) (kk (t + 2)) → kk t ≠ kk (t + 2) := by
    intro t hna heq
    have := haba t heq
    rw [heq] at this
    exact hna (adj_symm this)
  -- the type at step `t`, and its periodicity
  have hper_ev : ∀ t, ev (sseq G kk (t + w.length)) = ev (sseq G kk t) := fun t => by
    rw [sseq_add_len hw h, ev_add_sh]
  have hper_k : ∀ t, kk (t + w.length) = kk t := kseq_add_len hw
  have glob : ∀ (Ty : (Fin 3 → ℤ) → Fin 3 → Prop),
      (∀ t, Ty (ev (sseq G kk (t + 1))) (kk (t + 1)) → Ty (ev (sseq G kk (t + 2))) (kk (t + 2))) →
      Ty (ev G) (kk 0) → ∀ t, Ty (ev (sseq G kk t)) (kk t) := by
    intro Ty hstep h0 t
    have hall : ∀ t, Ty (ev (sseq G kk t)) (kk t) → Ty (ev (sseq G kk (t + 1))) (kk (t + 1)) := by
      intro t ht
      have e1 := hstep (t + w.length - 1)
      rw [show t + w.length - 1 + 1 = t + w.length by omega,
        show t + w.length - 1 + 2 = (t + 1) + w.length by omega, hper_ev, hper_ev, hper_k,
        hper_k] at e1
      exact e1 ht
    induction t with
    | zero => exact h0
    | succ t ih => exact hall t ih
  have hss0 := src_or_snk (hcorr 0)
  rcases hss0 with h0 | h0
  · -- all sources
    have hall := glob Src (fun t => type_prop Src Snk adj_src adj_snk nonadj_src src_snk id h hw
      hred hcorr hadjc hconnt hnoaba t) h0
    exact delta_zero_of_qk_zero h hw (fun t _ => energy h hw hall (fun t => (hinv t).2) hconn t)
  · -- all sinks: apply the energy argument to `−G`
    have hall := glob Snk (fun t => type_prop Snk Src adj_snk adj_src nonadj_snk
      (fun h1 h2 => src_snk h2 h1) Or.symm h hw hred hcorr hadjc hconnt hnoaba t) h0
    have hneg := h.neg
    have hsrc : ∀ t, Src (ev (sseq (-G) kk t)) (kk t) := fun t => by
      rw [sseq_neg, ev_neg, src_neg]; exact hall t
    have habs : ∀ t j, |ev (sseq (-G) kk t) j| = |ev (-G) j| := fun t j => by
      rw [sseq_neg, ev_neg, ev_neg]; simp only [Pi.neg_apply, abs_neg]; exact (hinv t).2 j
    have hconn' : Conn (ev (-G)) := by
      rw [ev_neg]; exact (conn_congr (fun j => by simp)).2 hconn
    have hz := energy hneg hw hsrc habs hconn'
    exact delta_zero_of_qk_zero h hw (fun t _ => by
      have := hz t
      rw [sseq_neg, qv_neg, Pi.neg_apply, neg_eq_zero] at this
      exact this)

end AcyclicCase

end GadgetMin
