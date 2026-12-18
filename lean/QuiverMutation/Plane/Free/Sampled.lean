import QuiverMutation.Plane.Free.FastLoop
/-! ## Executable single-sample descent

`compute` evaluates the spectral forms only at initialization. The parameter
`ready` is a proof, not a search bound. Neither the exact sign function nor
the comparison audit executes. -/
namespace QuiverMutation.Plane.Free.Fast
open Matrix Bit DyadicDescent Costed Sample Scalar
variable {n : ℕ} {U B : Mat n} {o : Equiv.Perm (Fin n)} {j : Fin n} {m : Meter}

def firstF (U : Mat n) (d : Forms n) (p : Sample.Point) : State n :=
  let b := (seed U d (env d p)).val.1
  ⟨b,b⟩

def ReadyAt (U : Mat n) (d : Forms n) (p : Sample.Point) :=
  (seed U d (env d p)).val.2 → Acc (Follow (env d p)) (firstF U d p)

def compute (U : Mat n) (d : Forms n) (p : Sample.Point) (ready : ReadyAt U d p) : Costed (Option (Mat n)) :=
  let E := env d p
  let b := seed U d E
  if h : b.val.2 = true then
    let out := run E ⟨b.val.1,b.val.1⟩ (ready h)
    ⟨out.val.map fun v => terminal U v,n+1+b.cost+out.cost+(n+1)⟩
  else ⟨none,n+1+b.cost⟩

variable (z : Start U j m) (p : Sample.Point) (unitU : IsUnitri U)
local notation "e" => audit z p
local notation "f" => flat (audit z p)
local notation "C" => cache U z.d p
local notation "W" => env z.d p
abbrev Silent (z : Start U j m) (p : Sample.Point) (h : IsUnitri U) :=
  (Free.reduceC (audit z p) 0 U h (admissible z p)).cost = 0

lemma seed_zero (zero : Silent z p unitU) : (Free.initial e).cost = 0 := by
  unfold Silent Free.reduceC at zero;dsimp only at zero;split at zero <;> simp only [zero_add,add_zero,Nat.add_eq_zero_iff] at zero
  · exact zero.1
  · exact zero
lemma tail_zero (zero : Silent z p unitU) (ok : (Free.initial e).val.2 = true) :
    (loop ((e).go 0 U) (first e) (terminates unitU (admissible z p) 0 ok)).cost = 0 := by
  rw [Silent,Free.reduceC,dif_pos ok] at zero;simpa only [zero_add,add_zero,Nat.add_eq_zero_iff] using
    (show _ from (Nat.add_eq_zero_iff.mp (Nat.add_eq_zero_iff.mp zero).1).2)
lemma prep_eq (zero : Silent z p unitU) : firstF U z.d p = state C (first e) := by
  have h := ((seed_sim z p).run (seed_zero z p unitU zero)).2.1
  unfold firstF first;rw [h];rfl
lemma ready (zero : Silent z p unitU) : ReadyAt U z.d p := by
  intro ok
  have h := ((seed_sim z p).run (seed_zero z p unitU zero)).2.1
  rw [h] at ok;rw [prep_eq z p unitU zero]
  exact accessible (go_sim z p) _ _ (tail_zero z p unitU zero ok)

lemma same_seed (zero : Silent z p unitU) :
    (seed U z.d W).val.2 = (Free.initial f).val.2 ∧ (seed U z.d W).cost = (Free.initial f).cost := by
  obtain ⟨a,b,c⟩ := (seed_sim z p).run (seed_zero z p unitU zero)
  rw [a,b];exact ⟨rfl,c⟩

lemma same_loop (zero : Silent z p unitU) (ok : (Free.initial f).val.2 = true)
    (b : Acc (Follows ((f).go (n+1) U)) (first f)) (c : Acc (Follow W) (firstF U z.d p)) :
    run W (firstF U z.d p) c = loop ((f).go (n+1) U) (first f) b := by
  have hr : first f = first e := by unfold first;rw [init_val]
  rw [init_val] at ok
  revert b c;rw [hr,prep_eq z p unitU zero];intro b c
  obtain ⟨x,y,r⟩ := (run_sim (go_sim z p) (fun _ => rfl) _ _ b c).run (tail_zero z p unitU zero ok)
  exact congrArg₂ Costed.mk (y.trans x.symm) r

lemma compute_eq (zero : Silent z p unitU) (cert : ReadyAt U z.d p) (pos : ∃ φ δ, Model f φ δ) :
    compute U z.d p cert = Free.reduceC f (n+1) U unitU pos := by
  obtain ⟨ok,h⟩ := same_seed z p unitU zero
  rw [compute, Free.reduceC];dsimp only
  split <;> split
  · rename_i a b
    have l := same_loop z p unitU zero b (terminates unitU pos (n+1) b) (cert a)
    unfold firstF first at l;dsimp only at l
    rw [l,h];simp only [terminal_eq]
  · rename_i a b;exact False.elim (b (ok.symm.trans a))
  · rename_i a b;exact False.elim (a (ok.trans b))
  · rw [h]

lemma flat_eq : flat (audit z p) = flat z.device := by
  have a (x) : ((audit z p).q x).val = (z.device.q x).val := by
    change z.d.ask (signU U) x = z.d.ask (plain z.s) x;rw [z.eq]
  have b (x) : ((audit z p).mark x).val = (z.device.mark x).val := by
    change z.d.verdict (signU U) x = z.d.verdict (plain z.s) x;rw [z.eq]
  unfold flat;congr 1
  · funext x;rw [a]
  · funext x;rw [b]

/-- A scalar unit is a bounded arithmetic block. This is the rational
execution, not the discrepancy checker nor a repriced call to `signU`. -/
def sampled (z : Start (companionAt B o) j m) (p : Sample.Point) (hp : p = pair B o) := do
  tick (n^3)
  compute (companionAt B o) z.d p (by
    subst p;exact ready z _ (companion_isUnitri _) (one_sample z))

lemma sampled_eq (z : Start (companionAt B o) j m) (p : Sample.Point) (hp : p = pair B o) :
    sampled z p hp = Scalar.reduce z (companion_isUnitri _) := by
  subst p
  have pos : ∃ φ δ, Model (flat (audit z (pair B o))) φ δ := by rw [flat_eq];exact admit z
  rw [sampled,compute_eq z _ (companion_isUnitri _) (one_sample z) _ pos]
  unfold Scalar.reduce
  have same (d g : Device n) (v : d = g) (l : ∃ φ δ, Model d φ δ) (r : ∃ φ δ, Model g φ δ) :
      Free.reduceC d (n+1) (companionAt B o) (companion_isUnitri _) l =
      Free.reduceC g (n+1) (companionAt B o) (companion_isUnitri _) r := by subst g;rfl
  rw [same _ _ (flat_eq z _) pos (admit z)]

theorem sampled_seven (z : Start (companionAt B o) j m) (p : Sample.Point) (hp : p = pair B o) :
    (sampled z p hp).val = (Free.reduceC z.device m.block (companionAt B o) (companion_isUnitri _) z.admitted).val ∧
    (sampled z p hp).cost ≤ 20000*n^7*((maxAbs B).size+1) := by
  rw [sampled_eq];exact descent_seven z (companion_isUnitri _)
end QuiverMutation.Plane.Free.Fast
