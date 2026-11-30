import QuiverMutation.WordProblem.Tower

open WordProblem

#print axioms t_comm_iff
#print axioms of_mem_closure_iff_of_good
#print axioms tower_good
#print axioms towerLift_letter
#print axioms towerLift_emb
#print axioms tower_letter_rel
#print axioms closure_ext
#print axioms transport_apply
#print axioms tower_letters_length

-- checks on the exported signatures
#check @t_comm_iff
#check @of_mem_closure_iff_of_good
#check @HNNData.transport
#check @transport_apply
#check @Tower.ext
#check @tower
#check @tower_letters_length
#check @Tower.letter
#check @tower_letter_rel
#check @Tower.closure
#check @closure_ext
#check @tower_good
#check @towerLift
#check @towerLift_emb
#check @towerLift_letter

-- definitional unfolding sanity check
example {G : Type} [Group G] (d : HNNData G) (ds : List (HNNData G)) :
    tower G (d :: ds) = (tower G ds).ext d := rfl
