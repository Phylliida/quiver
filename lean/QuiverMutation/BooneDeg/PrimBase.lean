import QuiverMutation.BooneDeg.TT
import QuiverMutation.BooneDeg.Prim9
import QuiverMutation.Ren.UniversalGroup.Computability.Words

/-!
# BOONEDEG, part A11: primitive recursiveness of the base-group data operations

Generic in the dimension `d` and in the coordinate rule list:

* vectors: `primrec_pi`, `primrec_vapp`, `primrec_vadd`/`vneg`/`vsub`, division by any constant (`primrec_divc`);
* coordinate embeddings: `pre`, `preL`, `lin`, `point`;
* base-group data: `shiftL`, `mulB`, `inP`, `sufOf`, `preOf`, `phiB`, `memB` (free reduction from
  `Ren.UniversalGroup.RecursiveWords.reduce_primrec`);
* rule-indexed families: `primrec_evConst`, `primrec_crlB` (a function of `(crl cr i, b, x)` that is primitive
  recursive for each fixed rule and sign is primitive recursive in `(i, b, x)`).
-/

namespace BooneDeg

open WordProblem WordProblem.AffineReach FreeGroup Tang

section Generic

variable {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]

theorem primrec_pi {n : ℕ} {g : α → Fin n → σ} (h : ∀ i, Primrec fun a => g a i) : Primrec g :=
  (Primrec.vector_get'.comp (Primrec.vector_ofFn h)).of_eq fun a => by funext i; simp

theorem primrec_vapp {n : ℕ} {g : α → Fin n → σ} (hg : Primrec g) (i : Fin n) :
    Primrec fun a => g a i :=
  Primrec.fin_app.comp hg (Primrec.const i)

theorem primrec_list_all {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).all (p a) := by
  refine (Primrec.list_foldr hf (Primrec.const true)
    (Primrec.and.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b l ih => simp only [List.foldr_cons, ih, List.all_cons]

/-- A family `f i` that is constant from `N` on and primitive recursive for each `i` is jointly
primitive recursive. -/
theorem primrec_evConst {f : ℕ → α → σ} (N : ℕ) (hf : ∀ i, Primrec (f i))
    (hN : ∀ i, N ≤ i → f i = f N) : Primrec₂ f := by
  induction N generalizing f with
  | zero =>
    exact ((hf 0).comp Primrec.snd).of_eq fun p => by rw [hN p.1 (Nat.zero_le _)]
  | succ N ih =>
    have hg : Primrec₂ fun i a => f (i + 1) a :=
      ih (f := fun i => f (i + 1)) (fun i => hf _) (fun i hi => hN _ (by omega))
    exact (Primrec.nat_casesOn Primrec.fst ((hf 0).comp Primrec.snd)
      (hg.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂).of_eq fun p => by
        rcases p with ⟨_ | i, a⟩ <;> rfl

theorem primrec_bool {G : Bool → α → σ} (h : ∀ b, Primrec (G b)) : Primrec₂ G :=
  (Primrec.cond Primrec.fst ((h true).comp Primrec.snd) ((h false).comp Primrec.snd)).of_eq fun p => by
    rcases p with ⟨_ | _, a⟩ <;> rfl

end Generic

/-! ### Integers and vectors -/

theorem primrec_divc (c : ℤ) : Primrec fun x : ℤ => x / c := by
  rcases lt_trichotomy c 0 with h | rfl | h
  · have hm : 0 < (-c).toNat := by omega
    refine (Primrec.int_neg (primrec_int_div _ hm)).of_eq fun x => ?_
    rw [Int.toNat_of_nonneg (by omega), Int.ediv_neg, neg_neg]
  · exact (Primrec.const 0).of_eq fun x => (Int.ediv_zero x).symm
  · exact (primrec_int_div c.toNat (by omega)).of_eq fun x => by rw [Int.toNat_of_nonneg h.le]

variable {α : Type*} [Primcodable α] {d : ℕ}

theorem primrec_vadd {f g : α → Vec d} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a + g a :=
  primrec_pi fun i => (Primrec.int_add (primrec_vapp hf i) (primrec_vapp hg i)).of_eq fun _ => rfl

theorem primrec_vneg {f : α → Vec d} (hf : Primrec f) : Primrec fun a => -f a :=
  primrec_pi fun i => (Primrec.int_neg (primrec_vapp hf i)).of_eq fun _ => rfl

theorem primrec_vsub {f g : α → Vec d} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a - g a :=
  primrec_pi fun i => (Primrec.int_sub (primrec_vapp hf i) (primrec_vapp hg i)).of_eq fun _ => rfl

/-! ### Coordinate embeddings -/

namespace CEmb

variable {r : ℕ} (E : CEmb r d)

theorem primrec_pre : Primrec E.pre :=
  primrec_pi fun i => ((primrec_divc (E.scale (E.piv i))).comp
    (Primrec.int_sub (primrec_vapp Primrec.id (E.piv i)) (Primrec.const (E.off (E.piv i))))).of_eq
      fun _ => rfl

theorem primrec_preL : Primrec E.preL :=
  primrec_pi fun i => ((primrec_divc (E.scale (E.piv i))).comp
    (primrec_vapp Primrec.id (E.piv i))).of_eq fun _ => rfl

theorem primrec_lin : Primrec E.lin := by
  refine primrec_pi fun j => ?_
  rcases h : E.sel j with _ | i
  · exact (Primrec.const 0).of_eq fun v => (E.lin_apply_none h).symm
  · exact (Primrec.int_mul (Primrec.const (E.scale j)) (primrec_vapp Primrec.id i)).of_eq fun v =>
      (E.lin_apply_some h).symm

theorem primrec_point : Primrec E.toEmb.point :=
  (primrec_vadd E.primrec_lin (Primrec.const E.off)).of_eq fun v => (E.point_eq v).symm

end CEmb

/-! ### Base-group data -/

theorem primrec_reduce : Primrec (FreeGroup.reduce : List (Vec d × Bool) → List (Vec d × Bool)) :=
  Ren.UniversalGroup.RecursiveWords.reduce_primrec

theorem primrec_shiftL : Primrec₂ (shiftL : Vec d → List (Vec d × Bool) → List (Vec d × Bool)) :=
  Primrec.list_map Primrec.snd
    (Primrec.pair (primrec_vsub (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.snd)).to₂

theorem primrec_mulB : Primrec₂ (mulB : BElt d → BElt d → BElt d) :=
  Primrec.pair (Primrec.list_append.comp (Primrec.fst.comp Primrec.fst)
      (primrec_shiftL.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)))
    (primrec_vadd (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

variable {r : ℕ} (E E₂ : CEmb r d)

theorem primrec_inP : Primrec (inP E) :=
  (Primrec.eq.comp (E.primrec_point.comp E.primrec_pre) Primrec.id).decide

theorem primrec_sufOf : Primrec (sufOf E) :=
  Primrec.list_reverse.comp
    ((Primrec.list_takeWhile ((primrec_inP E).comp Primrec.fst)).comp Primrec.list_reverse)

theorem primrec_preOf : Primrec (preOf E) :=
  Primrec.list_reverse.comp
    ((Primrec.list_dropWhile ((primrec_inP E).comp Primrec.fst)).comp Primrec.list_reverse)

theorem primrec_phiB : Primrec (phiB E E₂) :=
  Primrec.pair
    (Primrec.list_map Primrec.fst
      (Primrec.pair (E₂.primrec_point.comp (E.primrec_pre.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.snd.comp Primrec.snd)).to₂)
    (E₂.primrec_lin.comp (E.primrec_preL.comp Primrec.snd))

theorem primrec_linTest : Primrec fun v : Vec d => decide (E.lin (E.preL v) = v) :=
  (Primrec.eq.comp (E.primrec_lin.comp E.primrec_preL) Primrec.id).decide

theorem primrec_memB : Primrec fun x : BElt d => decide (memB E x) := by
  refine (Primrec.and.comp ((primrec_linTest E).comp Primrec.snd)
    (primrec_list_all (primrec_reduce.comp Primrec.fst)
      ((primrec_inP E).comp (Primrec.fst.comp Primrec.snd)).to₂)).of_eq fun x => ?_
  rw [Bool.eq_iff_iff]
  simp [memB, inP]

/-! ### Rule-indexed families -/

/-- The embedding of a rule selected by a sign (`true`: source). -/
def remb (c : CRule d) (b : Bool) : CEmb c.rank d := if b then c.src else c.dst

theorem embA_eq (cr : List (CRule d)) (i : ℕ) (b : Bool) : embA cr i b = remb (crl cr i) b := rfl

theorem crl_ge (cr : List (CRule d)) {i : ℕ} (hi : cr.length ≤ i) : crl cr i = crl cr cr.length := by
  simp only [crl]
  rw [List.getD_eq_default _ _ hi, List.getD_eq_default _ _ le_rfl]

variable {σ : Type*} [Primcodable σ]

/-- A function of `(crl cr i, b, x)` that is primitive recursive for each rule and sign is primitive
recursive in `(i, b, x)`. -/
theorem primrec_crlB (cr : List (CRule d)) {G : CRule d → Bool → α → σ} (hG : ∀ c b, Primrec (G c b)) :
    Primrec fun p : (ℕ × Bool) × α => G (crl cr p.1.1) p.1.2 p.2 := by
  have h1 : ∀ c, Primrec fun q : Bool × α => G c q.1 q.2 := fun c => primrec_bool (hG c)
  have h2 : Primrec₂ fun (i : ℕ) (q : Bool × α) => G (crl cr i) q.1 q.2 :=
    primrec_evConst (f := fun i (q : Bool × α) => G (crl cr i) q.1 q.2) cr.length (fun i => h1 _)
      fun i hi => by simp only [crl_ge cr hi]
  exact h2.comp (Primrec.fst.comp Primrec.fst) (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)

end BooneDeg
