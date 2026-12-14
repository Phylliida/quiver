import QuiverMutation.IceComp.JComp

/-!
# Membership in a subgroup of `ℤⁿ` is decidable (`ICEC-PROOF.md` Lemma 8.4 (e), the lattice `Λ`)

**`addSubgroup_dec`**: for every additive subgroup `Λ ≤ ℤⁿ` there is a primitive recursive Boolean test of
membership. Induction on `n`: the first coordinates of `Λ` form `dℤ`; pick `l ∈ Λ` with `l₀ = d`; then
`c ∈ Λ ⟺ ∃ m, |m| ≤ |c₀|, m d = c₀ ∧ tail(c − m l) ∈ Λ'` with `Λ' = {c' : (0, c') ∈ Λ}`.
(The test is not uniform in `Λ`: it is a fixed table, as in the paper.)
-/

namespace IceComp

open Tang

/-- Candidate multipliers `m` with `|m| ≤ |z|`. -/
def cands (z : ℤ) : List ℤ := List.map (fun i : ℕ => (i : ℤ) - (z.natAbs : ℤ)) (List.range (2 * z.natAbs + 1))

lemma mem_cands {z m : ℤ} (h : |m| ≤ |z|) : m ∈ cands z := by
  refine List.mem_map.2 ⟨(m + z.natAbs).toNat, List.mem_range.2 ?_, ?_⟩
  · have := abs_le.1 h; rw [Int.abs_eq_natAbs] at this; omega
  · have := abs_le.1 h; rw [Int.abs_eq_natAbs] at this; omega

lemma primrec_cands : Primrec cands :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
    primrec_natAbs) (Primrec.const 1))) (Primrec.int_sub (primrec_int_ofNat.comp Primrec.snd)
      (primrec_int_ofNat.comp (primrec_natAbs.comp Primrec.fst))).to₂

lemma primrec_tail {n : ℕ} : Primrec (Fin.tail : (Fin (n + 1) → ℤ) → Fin n → ℤ) :=
  primrec_finFun fun i => (Primrec.fin_app.comp Primrec.id (Primrec.const i.succ)).of_eq fun _ => rfl

/-- `c ↦ (0, c)`. -/
def cons0 (n : ℕ) : (Fin n → ℤ) →+ (Fin (n + 1) → ℤ) where
  toFun c := Fin.cons 0 c
  map_zero' := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_add' c c' := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- **Membership in any subgroup of `ℤⁿ` is primitive recursive.** -/
theorem addSubgroup_dec : ∀ (n : ℕ) (Λ : AddSubgroup (Fin n → ℤ)),
    ∃ f : (Fin n → ℤ) → Bool, Primrec f ∧ ∀ c, f c = true ↔ c ∈ Λ
  | 0, Λ => ⟨fun _ => true, Primrec.const _, fun c => by
      have : c = 0 := Subsingleton.elim _ _
      exact ⟨fun _ => this ▸ Λ.zero_mem, fun _ => rfl⟩⟩
  | n + 1, Λ => by
    classical
    obtain ⟨f', hf', hΛ'⟩ := addSubgroup_dec n (Λ.comap (cons0 n))
    set I : AddSubgroup ℤ := Λ.map (Pi.evalAddMonoidHom (fun _ => ℤ) 0)
    obtain ⟨d, hd⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top I).1 inferInstance
    have hdI : d ∈ I := hd ▸ AddSubgroup.mem_zmultiples d
    obtain ⟨l, hl, hl0⟩ := AddSubgroup.mem_map.1 hdI
    simp only [Pi.evalAddMonoidHom_apply] at hl0
    have htail : ∀ x : Fin (n + 1) → ℤ, x 0 = 0 → (f' (Fin.tail x) = true ↔ x ∈ Λ) := by
      intro x hx
      rw [hΛ', AddSubgroup.mem_comap]
      have : cons0 n (Fin.tail x) = x := by
        show Fin.cons 0 (Fin.tail x) = x
        rw [← hx]; exact Fin.cons_self_tail x
      rw [this]
    have hR : PrimrecRel fun (m : ℤ) (c : Fin (n + 1) → ℤ) => m * d = c 0 ∧ f' (Fin.tail (c - m • l)) = true :=
      PrimrecPred.and (Primrec.eq.comp (Primrec.int_mul Primrec.fst (Primrec.const d))
          (Primrec.fin_app.comp Primrec.snd (Primrec.const 0)))
        (Primrec.eq.comp (hf'.comp (primrec_tail.comp (primrec_finFun fun i =>
          (Primrec.int_sub (Primrec.fin_app.comp Primrec.snd (Primrec.const i))
            (Primrec.int_mul Primrec.fst (Primrec.const (l i)))).of_eq fun p => by simp)))
          (Primrec.const true))
    refine ⟨fun c => decide (∃ m ∈ cands (c 0), m * d = c 0 ∧ f' (Fin.tail (c - m • l)) = true), ?_, ?_⟩
    · exact ((PrimrecRel.exists_mem_list hR).comp (primrec_cands.comp
        (Primrec.fin_app.comp Primrec.id (Primrec.const 0))) Primrec.id).decide
    · intro c
      rw [decide_eq_true_iff]
      constructor
      · rintro ⟨m, -, hm, hf⟩
        have hx0 : (c - m • l) 0 = 0 := by simp [hl0, hm]
        have hx := (htail _ hx0).1 hf
        have : c = (c - m • l) + m • l := by abel
        rw [this]; exact add_mem hx (zsmul_mem hl m)
      · intro hc
        have hc0 : c 0 ∈ I := AddSubgroup.mem_map.2 ⟨c, hc, rfl⟩
        rw [← hd, AddSubgroup.mem_zmultiples_iff] at hc0
        obtain ⟨q, hq⟩ := hc0
        simp only [smul_eq_mul] at hq
        by_cases hd0 : d = 0
        · subst hd0
          have h0 : c 0 = 0 := by rw [← hq]; ring
          refine ⟨0, mem_cands (by simp), by simp [h0], ?_⟩
          rw [zero_smul, sub_zero]; exact (htail c h0).2 hc
        · refine ⟨q, mem_cands ?_, hq, ?_⟩
          · rw [← hq, abs_mul]
            exact le_mul_of_one_le_right (abs_nonneg q) (Int.one_le_abs hd0)
          · refine (htail _ (by simp [hl0, hq])).2 (sub_mem hc (zsmul_mem hl q))

end IceComp
