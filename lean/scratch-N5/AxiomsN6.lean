import QuiverMutation.WordProblem.AanderaaCohen

open WordProblem

#print axioms ac_main
#print axioms halting_mem_tGen
#print axioms tGen_le
#print axioms acDatum_φ
#print axioms θsrc_tt
#print axioms θtgt_tt
#check @ac_main
#check @halting_mem_tGen
#check @acTower_letter_rel
#print axioms acTower_hys
-- N7-style use: towerLift into any group, typed as a hom out of (acTower mm).P
noncomputable example (mm : ModMachine) {Q : Type} [Group Q] (f : G →* Q) (ys : ℕ → Q)
    (hyp : ∀ j (hj : j < mm.quads.length) (g : G),
      ys j * f (θsrc mm mm.quads[j] g) = f (θtgt mm mm.quads[j] g) * ys j) :
    (acTower mm).P →* Q :=
  towerLift (mm.quads.map (acDatum mm)) f ys (acTower_hys mm f ys hyp)
