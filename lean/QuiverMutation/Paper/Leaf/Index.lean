import QuiverMutation.Paper.Leaf.Main

/-!
# Paper Section 7 (leaf reduction): index of formalized statements, in paper order

Statements: `docs/dyadic-descent/leaf/LEAF-PROOF.md` §1 (new Section 7 replacing draft 4's §7).
-/

open QuiverMutation QuiverMutation.Paper

-- §7 Notation: the quiver `B̂_v` (new vertex `w = 0`, three arrows `w → v`)
#check @leaf
-- Lemma 7.1(a): `B̂_v` mutation-acyclic ⇒ `B` mutation-acyclic
#check @lemma_7_1_a
-- Lemma 7.1(b) (draft 7; was 7.1(c)): `S(B̂_v)` indefinite; `B̂_v` connected if `B` is
#check @lemma_7_1_c
-- (not a paper statement since draft 7) a sequence avoiding `v` that makes `B` acyclic ⇒ `B̂_v` mutation-acyclic
#check @lemma_7_1_b
-- Lemma 7.2 (leaf form): connected, mutation-acyclic, `S` psd ⇒ some `B̂_v` mutation-acyclic;
-- `S` positive definite ⇒ every `B̂_v` mutation-acyclic
#check @lemma_7_2
-- Corollary 7.3
#check @cor_7_3

-- Ingredients (LEAN-ROUTE §1)
#check @Leaf.mutateSeq_map_succ_leafExt   -- leaf-row lemma (M1)
#check @Leaf.seedOf_C_row                 -- rows of `C` follow the frozen-row rule
#check @Leaf.rowGood_of_dvec              -- row criterion (M2)
#check @Leaf.good_of_tauD                 -- re-rooting (M3)
#check @Leaf.good_of_tauInvD
#check @Leaf.good_of_posDef               -- Dynkin type (M4a)
#check @Leaf.exists_good_of_affine        -- affine type (M4b)
#check @Leaf.type_input                   -- type input (M5)
#check @Leaf.leaf_of_good                 -- assembly (M6)
