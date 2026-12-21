import QuiverMutation.TLPSurf.Index
import QuiverMutation.TLPSurf.TypeD
import QuiverMutation.TLPSurf.AffineA

/-! Axiom check for the TLPSURF headline theorems (only `propext`, `Classical.choice`, `Quot.sound`
may appear). -/

#print axioms QuiverMutation.TLP.Polygon.tlp_typeA_iff
#print axioms QuiverMutation.TLP.Polygon.tlpOnline_typeA
#print axioms QuiverMutation.TLP.Polygon.tlp_iff_tlpOnline_typeA
#print axioms QuiverMutation.TLP.Polygon.mT_spec
#print axioms QuiverMutation.TLP.Polygon.polyB_flip
-- M2 (type D), intermediate
#print axioms QuiverMutation.TLP.Punctured.isDTri_dflip
#print axioms QuiverMutation.TLP.Punctured.dflip_dflip
#print axioms QuiverMutation.TLP.Punctured.polyD_dflip
#print axioms QuiverMutation.TLP.Punctured.gauge_dflip
#print axioms QuiverMutation.TLP.Punctured.exists_refD
#print axioms QuiverMutation.TLP.Punctured.tlpOnline_typeD
#print axioms QuiverMutation.TLP.Punctured.exists_heightsD_of_tlp
#print axioms QuiverMutation.TLP.Punctured.test_of_tlpD
#print axioms QuiverMutation.TLP.Punctured.tlp_typeD_iff
#print axioms QuiverMutation.TLP.Punctured.tlp_iff_tlpOnline_typeD
-- M3 (affine type A), TLPSURF4
#print axioms QuiverMutation.TLP.Annulus.annB_aflip
#print axioms QuiverMutation.TLP.Annulus.annB_recut
#print axioms QuiverMutation.TLP.Annulus.ASt.step_B
#print axioms QuiverMutation.TLP.Annulus.ASt.exists_refA
#print axioms QuiverMutation.TLP.Annulus.tlpOnline_affineA
#print axioms QuiverMutation.TLP.Annulus.tlp_affineA_nec
#print axioms QuiverMutation.TLP.Annulus.tlp_affineA_iff_small
-- M3 (affine type A), TLPSURF5
#print axioms QuiverMutation.TLP.Annulus.ASt.nec_outer
#print axioms QuiverMutation.TLP.Annulus.ASt.nec_inner
#print axioms QuiverMutation.TLP.Annulus.tlp_affineA_iff
#print axioms QuiverMutation.TLP.Annulus.tlp_iff_tlpOnline_affineA
