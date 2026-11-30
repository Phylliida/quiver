import QuiverMutation.Exec.Export
namespace Exec
open WordProblem Tang QuiverMutation Matrix
variable (m : ℕ)

theorem mem_gadsAt (h : Fr (Fin m × Bool) V4) (g : Gad (Fin m × Bool) V4) :
    (Sum.inl (Sum.inl (Sum.inr g)) : Ix m) ∈ gadsAt m h ↔ g.1.1 = h ∨ g.1.2 = h := by
  obtain ⟨⟨f1, f2⟩, c⟩ := g
  simp only [gadsAt, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq,
    Sum.inr.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨f, -, c', -, ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨f2, mem_allFr m _, c, mem_allFin4 _, Or.inl ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · exact ⟨f1, mem_allFr m _, c, mem_allFin4 _, Or.inr ⟨⟨rfl, rfl⟩, rfl⟩⟩

theorem mem_cand_of_ne {E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ} {p : Fr (Fin m × Bool) V4 → ℕ}
    {d : V4 → Fin m × Bool → ℤ} {x y : Ix m} (h : M7 E p d x y ≠ 0) : y ∈ cand m x := by
  rcases x with ((a | g) | (s | c)) | t <;> rcases y with ((b | g') | (s' | c')) | t'
  all_goals simp only [M7, attach, M6s, scale, lam, M6, actBlock, frRow, mkRow, gadRow, att,
    triBlock] at h
  all_goals simp only [cand, trisAt, List.mem_append, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false, mem_gadsAt]
  all_goals (try simp_all)
  all_goals first
    | exact mem_allKp m _
    | exact Or.inl (mem_allKp m _)
    | exact mem_allV4 _
    | exact ⟨_, mem_allFin4 _, rfl⟩
    | exact ⟨_, mem_allFin3 _, rfl⟩
    | (by_contra hc; push Not at hc
       rw [if_neg (Ne.symm hc.1), if_neg (Ne.symm hc.2)] at h; exact h.2 rfl)
    | (by_contra hc; push Not at hc
       rw [if_neg hc.1, if_neg hc.2] at h; exact h.2 rfl)
    | (obtain ⟨b1, b2⟩ := b; obtain ⟨rfl, -⟩ := h; cases b2 <;> simp)
    | (obtain ⟨t1, t2, t3⟩ := t'; obtain ⟨rfl, rfl, -⟩ := h; cases t2 <;> simp)
end Exec
