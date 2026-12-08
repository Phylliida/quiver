import QuiverMutation.FPSTConj.Scan
import QuiverMutation.FPSTData.ADE

/-!
# Lemma A: the quivers of the `A_n` divides

FPST Prop. 18.7 (Callahan, Chislenko; FPST Fig. 64): the divides of real morsifications of the simple
singularity `A_n` are (i) two intervals crossing `(n+1)/2` times (`n` odd), (ii) a closed curve with `(n-1)/2`
self-crossings (`n` odd; for `n = 1` a circle), (iii) an interval and ... crossing `n/2` times with one closed end
(`n` even). As scannable divides with `2` strands these are `chain K EL ER`: `K` crossings at level `1`, with a cap
at the left (resp. right) end iff `EL` (resp. `ER`): (i) `chain ((n+1)/2) false false`, (ii)
`chain ((n-1)/2) true true`, (iii) `chain (n/2) false true` (or its mirror image `chain (n/2) true false`).

`chain_quiver`: the quiver of `chain K EL ER` is, after an explicit relabelling, the alternating path `pathAlt n`
(if `EL`) or its reversal (if not), `n = 2K + EL + ER - 1`. This is FPC's Lemma A
(`docs/formalization-survey/fpst/DECIDABILITY-NOTE.md`), now proved for all `K`.
-/

namespace QuiverMutation.FPSTConj

open FPSTData

/-- The two-strand scannable divide with `K` crossings and caps at the left/right end iff `EL`/`ER`. -/
def chain (K : ℕ) (EL ER : Bool) : ScanDivide :=
  ⟨if EL then [1] else [], List.replicate K 1, if ER then [1] else []⟩

namespace Chain

variable (K : ℕ) (EL ER : Bool)

lemma L_len (EL : Bool) : (if EL then [1] else ([] : List ℕ)).length = EL.toNat := by cases EL <;> rfl

lemma N_eq : (chain K EL ER).N = EL.toNat + K + ER.toNat := by
  simp only [chain, ScanDivide.N, L_len, List.length_replicate]

lemma lvl {x : ℕ} (hx : x < (chain K EL ER).N) : ((chain K EL ER).ev x).lvl = 1 :=
  ScanDivide.ev_lvl_of_forall _ (by cases EL <;> cases ER <;> simp [chain] <;> omega) hx

lemma node (x : ℕ) : ((chain K EL ER).ev x).node = true ↔ EL.toNat ≤ x ∧ x < EL.toNat + K := by
  rw [ScanDivide.ev_node_iff]; simp only [chain, L_len, List.length_replicate]

variable {K EL ER}

lemma hasPrev_iff {e : ℕ} (he : e < (chain K EL ER).N) : HasPrev (chain K EL ER).ev e ↔ 1 ≤ e := by
  constructor
  · rintro ⟨p, hp, -⟩; omega
  · intro h; exact hasPrev_of (p := e - 1) (by omega) (by rw [lvl K EL ER (by omega), lvl K EL ER he])

lemma prv_eq {e : ℕ} (he : e < (chain K EL ER).N) (h1 : 1 ≤ e) : prv (chain K EL ER).ev e = e - 1 :=
  prv_eq_of (by omega) (by rw [lvl K EL ER (by omega), lvl K EL ER he]) (fun q hq hqe => by omega)

lemma NR_iff {x e : ℕ} (hx : x < (chain K EL ER).N) (he : e < (chain K EL ER).N) (h1 : 1 ≤ e) :
    NR (chain K EL ER).ev x e ↔ (e = x + 1 ∨ e = x) := by
  unfold NR; rw [lvl K EL ER hx, lvl K EL ER he, prv_eq he h1]; omega

lemma not_RR {e f : ℕ} (he : e < (chain K EL ER).N) (hf : f < (chain K EL ER).N) :
    ¬ RR (chain K EL ER).ev e f := by
  unfold RR; rw [lvl K EL ER he, lvl K EL ER hf]; omega

/-- Number of vertices of `Q(chain K EL ER)`. -/
def n (K : ℕ) (EL ER : Bool) : ℕ := 2 * K + EL.toNat + ER.toNat - 1

lemma toNat_le (b : Bool) : b.toNat ≤ 1 := by cases b <;> simp

lemma bnd_node {i : ℕ} (hi : i < n K EL ER) (hp : (i + EL.toNat) % 2 = 0) :
    (i + EL.toNat) / 2 < (chain K EL ER).N ∧ EL.toNat ≤ (i + EL.toNat) / 2 ∧
      (i + EL.toNat) / 2 < EL.toNat + K := by
  rw [N_eq]; unfold n at hi; cases EL <;> cases ER <;> simp at hi hp ⊢ <;> omega

lemma bnd_reg {i : ℕ} (hi : i < n K EL ER) (hp : ¬ (i + EL.toNat) % 2 = 0) :
    (i + EL.toNat + 1) / 2 < (chain K EL ER).N ∧ 1 ≤ (i + EL.toNat + 1) / 2 := by
  rw [N_eq]; unfold n at hi; cases EL <;> cases ER <;> simp at hi hp ⊢ <;> omega

/-- Vertex with label `i` (labels along the path; half-position `h = i + EL`: nodes at even `h = 2x`, regions at
odd `h = 2e - 1`). -/
def vert (i : Fin (n K EL ER)) : (chain K EL ER).V :=
  if hp : (i.1 + EL.toNat) % 2 = 0 then
    ⟨(true, ⟨(i.1 + EL.toNat) / 2, (bnd_node i.2 hp).1⟩),
     by simp only [IsVert, ↓reduceIte]; rw [node]; exact (bnd_node i.2 hp).2⟩
  else
    ⟨(false, ⟨(i.1 + EL.toNat + 1) / 2, (bnd_reg i.2 hp).1⟩),
     by simp only [IsVert, Bool.false_eq_true, ↓reduceIte]; rw [hasPrev_iff (bnd_reg i.2 hp).1]
        exact (bnd_reg i.2 hp).2⟩

lemma lab_node_bnd {x : ℕ} (hx : x < (chain K EL ER).N) (h : EL.toNat ≤ x ∧ x < EL.toNat + K) :
    2 * x - EL.toNat < n K EL ER := by
  rw [N_eq] at hx; unfold n; cases EL <;> cases ER <;> simp at hx h ⊢ <;> omega

lemma lab_reg_bnd {e : ℕ} (he : e < (chain K EL ER).N) (h : 1 ≤ e) :
    2 * e - 1 - EL.toNat < n K EL ER := by
  rw [N_eq] at he; unfold n; cases EL <;> cases ER <;> simp at he h ⊢ <;> omega

/-- Label of a vertex. -/
def lab (v : (chain K EL ER).V) : Fin (n K EL ER) :=
  if hb : v.1.1 then ⟨2 * v.1.2.1 - EL.toNat, lab_node_bnd v.1.2.2 (by
      have := v.2; simp only [IsVert, hb, ↓reduceIte] at this; exact (node K EL ER _).1 this)⟩
  else ⟨2 * v.1.2.1 - 1 - EL.toNat, lab_reg_bnd v.1.2.2 (by
      have := v.2; simp only [IsVert, hb, Bool.false_eq_true, ↓reduceIte] at this
      exact (hasPrev_iff v.1.2.2).1 this)⟩

/-- The relabelling `Fin n ≃ vertices of Q(chain K EL ER)`. -/
def equiv : Fin (n K EL ER) ≃ (chain K EL ER).V where
  toFun := vert
  invFun := lab
  left_inv i := by
    obtain ⟨i, hi⟩ := i
    apply Fin.ext
    have h1 := toNat_le EL
    by_cases hp : (i + EL.toNat) % 2 = 0
    · simp only [vert, hp, ↓reduceDIte, lab, ↓reduceIte]; omega
    · simp only [vert, hp, ↓reduceDIte, lab, Bool.false_eq_true, ↓reduceIte]; omega
  right_inv v := by
    obtain ⟨⟨b, x, hx⟩, hv⟩ := v
    have h0 := toNat_le EL
    cases b
    · have hv' := hv
      simp only [IsVert, Bool.false_eq_true, ↓reduceIte] at hv'
      have h1 := (hasPrev_iff hx).1 hv'
      have hp : ¬ (2 * x - 1 - EL.toNat + EL.toNat) % 2 = 0 := by omega
      simp only [lab, Bool.false_eq_true, ↓reduceDIte, vert, hp]
      apply Subtype.ext; simp only [Prod.mk.injEq, true_and, Fin.ext_iff]; omega
    · have hv' := hv
      simp only [IsVert, ↓reduceIte] at hv'
      have h1 := (node K EL ER x).1 hv'
      have hp : (2 * x - EL.toNat + EL.toNat) % 2 = 0 := by omega
      simp only [lab, ↓reduceDIte, vert, hp]
      apply Subtype.ext; simp only [Prod.mk.injEq, true_and, Fin.ext_iff]; omega

lemma sgn_one : sgn 1 = -1 := rfl

/-- **Lemma A.** The quiver of the `A_n` divide `chain K EL ER` is the alternating path `pathAlt n` (if the left
end is capped) or its reversal, after the relabelling `Chain.equiv`. -/
theorem quiver_eq : (chain K EL ER).quiver.submatrix equiv equiv =
    if EL then pathAlt (n K EL ER) else -pathAlt (n K EL ER) := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  have h0 := toNat_le EL
  simp only [Matrix.submatrix_apply, ScanDivide.quiver, scanQuiver, equiv, Equiv.coe_fn_mk]
  by_cases hpi : (i + EL.toNat) % 2 = 0 <;> by_cases hpj : (j + EL.toNat) % 2 = 0
  · simp only [vert, hpi, hpj, ↓reduceDIte, qv]
    cases EL <;> simp [pathAlt] <;> omega
  · have hb := bnd_node hi hpi
    have hr := bnd_reg hj hpj
    simp only [vert, hpi, hpj, ↓reduceDIte, qv]
    rw [if_congr (NR_iff hb.1 hr.1 hr.2) rfl rfl, lvl K EL ER hr.1, sgn_one]
    cases EL <;> simp [pathAlt] at hpi hpj ⊢ <;> split_ifs <;> omega
  · have hb := bnd_node hj hpj
    have hr := bnd_reg hi hpi
    simp only [vert, hpi, hpj, ↓reduceDIte, qv]
    rw [if_congr (NR_iff hb.1 hr.1 hr.2) rfl rfl, lvl K EL ER hr.1, sgn_one]
    cases EL <;> simp [pathAlt] at hpi hpj ⊢ <;> split_ifs <;> omega
  · have hri := bnd_reg hi hpi
    have hrj := bnd_reg hj hpj
    simp only [vert, hpi, hpj, ↓reduceDIte, qv]
    rw [if_neg (not_RR hri.1 hrj.1), if_neg (not_RR hrj.1 hri.1)]
    cases EL <;> simp [pathAlt] at hpi hpj ⊢ <;> split_ifs <;> omega

end Chain

end QuiverMutation.FPSTConj

namespace QuiverMutation.FPSTConj

open FPSTData

/-- The `A_n` divides of FPST Prop. 18.7 (Fig. 64) satisfy FPC's predicate `IsSimpleDivideQuiver (A n)`. -/
theorem chain_isSimpleDivideQuiver (K : ℕ) (EL ER : Bool) (h : 1 ≤ Chain.n K EL ER) :
    IsSimpleDivideQuiver (.A (Chain.n K EL ER))
      ((chain K EL ER).quiver.submatrix Chain.equiv Chain.equiv : Mat (Chain.n K EL ER)) := by
  refine ⟨rfl, h, 1, ?_⟩
  rw [Chain.quiver_eq]
  cases EL
  · right; simp [relabel_one]
  · left; simp [relabel_one]

end QuiverMutation.FPSTConj
