import QuiverMutation.SpectralExists

/-!
# Strict dominance of the spectral radius

Formerly this file derived `spectral_dominant` from the literature axiom `preinj_limit` (limits of
preinjective classes, Dlab–Ringel / de la Peña–Takane as stated by Lenzing–de la Peña). Strict
dominance is now part of the Perron–Frobenius output of Ringel's argument and the bipartite case
(`spectral_dominant` in `SpectralExists.lean`); the axiom has been removed. This file is kept so
that existing imports continue to work.
-/
