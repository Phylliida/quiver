import QuiverMutation.GenPSet
import QuiverMutation.AxisFacts

/-! # `AxisFacts` holds (no axioms) -/

namespace QuiverMutation

variable {n : ℕ} {B : Mat n}

/-- The axis facts, from `ellP_yp_pos_comb`, `pq_ne_zero` and `perron_regular'`. -/
theorem axisFacts (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) : AxisFacts sd where
  ellP_yp := ellP_yp_pos_comb hskew hup hconn hwild sd
  pq_ne h := pq_ne_zero hskew hup hconn hwild sd h
  perron h1 h2 h3 := perron_regular' hskew hup hconn hwild sd h1 h2 h3

end QuiverMutation
