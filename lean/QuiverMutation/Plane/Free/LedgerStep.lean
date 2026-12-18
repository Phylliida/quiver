import QuiverMutation.Plane.Free.LedgerMove
namespace QuiverMutation.Plane.Free.Ledger
open Matrix Bit Costed DyadicDescent Scalar
variable {n k : ℕ} {a δ f t M : ℝ} {φ : Fin n → ℝ} {b ref d : Basis n}
    {e : Device n} {i j x y : Fin n} {U : Mat n} {reset : Bool} {m : Act}

lemma jump_info (lim : Limit e φ δ k) (nn : ∀ l, 0 ≤ heights φ b l)
    {l : ℕ}
    (p : (e.propose b i j (b.contact U i j)).val = some ⟨x,y,.jump l⟩) :
    ValidBits φ δ (b.X x) (b.X y) (.jump l) ∧ heights φ b y-heights φ b x ≤ heights φ b x := by
  have prop := proposal lim.toModel nn p
  have positive : 0 < b.contact U i j := prop.nn.lt_of_ne (by
    intro h;have z := (prop.zero h.symm).2.2;cases z)
  simp only [Device.propose,if_neg (not_lt.mpr positive.le),if_neg positive.ne',val_bind,small_val] at p
  cases sh : shorter (raw e.q) b (b.contact U i j) i j with
  | none => rw [sh] at p;cases p
  | some xy =>
    obtain ⟨x',y'⟩ := xy
    rw [sh] at p
    simp only [val_bind,val_pure,Option.map_eq_some_iff] at p
    obtain ⟨act,hp,eq⟩ := p;cases eq
    have gap := action_gap lim.toModel hp rfl
    refine ⟨?_,by rw [ev_sub'] at gap;exact gap.2⟩
    intro m hm;cases hm
    rw [Device.action,val_bind] at hp
    split at hp
    · split at hp
      · rw [Device.jump] at hp;dsimp only at hp;split at hp
        · rename_i a
          have pos := lim.pos.trans_le gap.1
          have val := divide_value lim.ex pos gap.2 (e.ends (b.X x) _ a.1 a.2.1)
          simp only [val,Option.some.injEq,Act.jump.injEq] at hp
          rw [← hp]
          refine ⟨gap.1, (le_div_iff₀ pos).mp ?_⟩
          rw [←Int.cast_natCast,Int.toNat_of_nonneg (Int.floor_nonneg.mpr (div_nonneg (show 0 ≤ ev φ (b.X x) from nn x) pos.le))]
          exact Int.floor_le _
        · cases hp
      · cases hp
    · cases hp

lemma step_entry (lim : Limit e φ δ k) (s : Scale a δ) (kept : Kept U e φ b)
    (le : ∀ l, heights φ b l ≤ 2^k*δ) (ne : x ≠ y)
    (pr : (e.propose b i j (b.contact U i j)).val = some ⟨x,y,m⟩)
    (ac : Accepted e φ ref b (b.perform U x y m) x y (b.contact U i j) m reset)
    (u : 1 ≤ f) (losses : ∀ z, wt a δ (heights φ b z) ≤ f * wt a δ (heights φ (b.perform U x y m) z))
    (pos : 1 ≤ t) (mp : 0 ≤ M) (tiny : t*2^(k+2) ≤ a*δ)
    (old : Entries a δ φ b (M*t)) : Entries a δ φ (b.perform U x y m) (M*f^5*(t+1)) := by
  let d := b.perform U x y m
  have nn := kept.reach.nn lim.ex
  have p := proposal lim.toModel nn pr
  have ce : b.contact U x y = b.contact U i j := by
    rcases p.dir with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;rfl;exact b.symm U _ _
  have cn : 0 ≤ (b.contact U x y:ℝ) := by rw [ce];exact_mod_cast p.nn
  have tp : 0 ≤ t := by linarith
  have fp : 0 ≤ f := by linarith
  have up : M*t ≤ M*f^5*(t+1) := by
    calc M*t = M*1*t := by ring
         _ ≤ _ := by gcongr;exact one_le_pow₀ u;linarith
  intro z j'
  change |(d.X z j' : ℝ)| ≤ _ * wt _ _ (heights φ d z)
  by_cases same : b.X z = d.X z
  · unfold heights;rw [←same];exact (old _ _).trans (mul_le_mul_of_nonneg_right up (s.wp _).le)
  have high := touched lim.toModel kept p ac ne z same
  have xy : z = x ∨ z = y := by
    by_contra! h;exact same (same_other m _ h.1 h.2).symm
  by_cases jump : Device.division m = true
  · cases m with
    | sub | flip => cases jump
    | jump l =>
      obtain ⟨v,dt⟩ := jump_info lim nn pr
      apply (div_entry s ne rfl ac.dec v (p.gap rfl) dt losses (mul_nonneg mp tp) old _ j' xy).trans
      apply mul_le_mul_of_nonneg_right _ (s.wp _).le
      rw [mul_right_comm M t];gcongr;linarith
  have zy : z = y := xy.resolve_left (by
    rintro rfl;apply same;unfold d
    cases m with
    | sub => exact (sub_x ne).symm
    | flip => exact (flip_x ne).symm
    | jump => exact absurd rfl jump)
  subst z
  let c := b.contact U x y
  have way : d.X y = b.X y - c • b.X x ∨
      d.X y = c • b.X x - b.X y ∧ 2 * heights φ d y ≤ heights φ b y := by
    unfold d c;cases m with
    | sub => exact Or.inl (sub_y ..)
    | flip => exact Or.inr ⟨flip_y ..,ac.half.resolve_left (by simp)⟩
    | jump => exact absurd rfl jump
  have eq : heights φ d y = heights φ b y - (c:ℝ)*heights φ b x ∨
      heights φ d y = (c:ℝ)*heights φ b x-heights φ b y ∧ 2*heights φ d y ≤ heights φ b y := by
    rcases way with h|⟨h,lh⟩
    · left;unfold heights;rw [h,ev_sub',ev_smul]
    · right;refine ⟨?_,lh⟩;unfold heights;rw [h,ev_sub',ev_smul]
  have bound : (c:ℝ) ≤ 2^(k+2) := by
    have v : d.X y = b.X y - c • b.X x ∨ d.X y = c • b.X x - b.X y := way.imp_right (·.1)
    have bd (z) : |ev φ (b.X z)| ≤ 2^k*δ := (abs_of_nonneg (nn z)).trans_le (le z)
    have out : |ev φ (d.X y)| ≤ 2^k*δ := (abs_of_nonneg (ac.dec.nn y)).trans_le ((ac.dec.le y).trans (le y))
    have h := lim.sub _ _ c (kept.ok x) (kept.ok y) (by
      have ok : (e.verdict (d.X y)).column := ac.yok
      rcases v with e|e <;> rw [e] at ok <;> tauto) (bd _) (bd _) (by
        rcases v with e|e
        · rwa [←e]
        · rw [e,←neg_sub,ev_neg,abs_neg] at out
          exact out)
    exact_mod_cast (le_abs_self c).trans h
  have pay := ordinary_est s high u (losses y) (ac.dec.nn y) eq pos
    (fun _ => (mul_le_mul_of_nonneg_left bound tp).trans tiny)
  have raw : |(d.X y j':ℝ)| ≤ |(b.X y j':ℝ)| + (c:ℝ)*|(b.X x j':ℝ)| := by
    rcases way with h|⟨h,_⟩
    · rw [h];simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sub,Int.cast_mul]
      simpa only [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ c from cn)] using abs_sub (b.X y j':ℝ) ((c:ℝ)*(b.X x j'))
    · rw [h];simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sub,Int.cast_mul,abs_sub_comm ((c:ℝ)*_)]
      simpa only [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ c from cn)] using abs_sub (b.X y j':ℝ) ((c:ℝ)*(b.X x j'))
  apply (raw.trans (add_le_add (old _ _) (mul_le_mul_of_nonneg_left (old _ _) cn))).trans
  unfold d c at *;linarith only [mul_le_mul_of_nonneg_left pay mp]
end QuiverMutation.Plane.Free.Ledger
