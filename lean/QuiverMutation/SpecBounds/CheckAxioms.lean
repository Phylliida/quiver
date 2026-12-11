import QuiverMutation.SpecBounds.PerronGap
import QuiverMutation.SpecBounds.SignTest
import QuiverMutation.SpecBounds.CertStageE

open SpecBounds

#print axioms perron_gap
#print axioms two_le_rho_pow
#print axioms hadamard_cols
#print axioms hadamard_rows
#print axioms one_le_norm_det_vandermonde
#print axioms det_vandermonde_append
#print axioms frobenius_dvd
#print axioms exists_conj
#print axioms sign_add_eq_sign_pow_add
#print axioms sign_rpow_query
#print axioms sign_linear_query
#print axioms finrank_adjoin_le
#print axioms queryPoly_mem_adjoin

-- m-bound (R15.3), SMALL3
#print axioms SpecBounds.norm_value_lower
#print axioms SpecBounds.mahlerProd_le_of_circle
#print axioms SpecBounds.max_one_norm_root_le
#print axioms QuiverMutation.Endpoint.adj_eq
#print axioms QuiverMutation.Endpoint.mahlerProd_cox_le
#print axioms QuiverMutation.Endpoint.endpoint_upper
#print axioms QuiverMutation.Endpoint.endpoint_lower
#print axioms QuiverMutation.Endpoint.endpoint_ratio
#print axioms QuiverMutation.Endpoint.least_ethr_le_lehmer
#print axioms QuiverMutation.Endpoint.least_ethr_le_gap
#print axioms QuiverMutation.Endpoint.least_ethr_le_poly
#print axioms QuiverMutation.CertStage.cert_stage_E
#print axioms QuiverMutation.CertStage.cert_exp
#print axioms QuiverMutation.CertStage.least_cert_exp
