# Moonshot "window": small windows / tau-distance, and provable caps on NO inputs
Started 2026-11-11 (late). Folder: docs/moonshots/window; code in code/.
Read: writeup SS2-7, descent/REPORT.md, classes/NOTES.md (do not duplicate class selection / one-descent work).

## Key observation (to be proved carefully + tested)  -- "Sign sweep" / good set G(sigma)
Let Gamma be an obtuse basis from Descent at phi_s (code: heights of s^2 lam_+ + lam_-), with triangular Gram.
Gamma is obtained by moves, so e_k is a real root of Q_Gamma in Gamma-coordinates (Thm A proof), hence
sign-coherent (Kac). phi_s > 0 on every gamma_i, so the sign of row k of C_m is sgn phi_s(c^m e_k)
= sgn( s^2 rho^{2m} lam_+(e_k) + lam_-(e_k) ).  So
   Certify(U, Gamma, m) succeeds  <=>  theta := s^2 rho^{2m} lies in
   G(sigma) := { theta > 0 : StOk(U, +-eps(theta)) },  eps(theta)_k = sgn(theta lam_+(e_k) + lam_-(e_k)).
G(sigma) depends only on U and lam_+-: a union of open intervals between the breakpoints
theta_k = -lam_-(e_k)/lam_+(e_k) (those > 0); tails (0,min) / (max,inf) <=> sign test with lam_- / lam_+.
=> the certificate window (Gelfand bound, spectral gap) is unnecessary: certifying m are computed exactly.
Completeness side (Thm B'/D proof): at the seed order sigma_t of a seed t of the pattern of Q_1 = Q_{Sigma_{u1}},
theta_1 = |kappa_-|/(|kappa_+| u1) lies in G(sigma_t) => G nonempty; and at ANY generic theta in G(sigma_t) the descent
ends at a slice chamber => certificate with m = 0.

## Plan
1. code/gset.py: exact + float G(sigma); check "Certify at (s,m) <=> s^2 rho^2m in G" against M.certify on YES inputs.
2. Experiments on YES inputs: G structure (interval lengths in units of log rho^2), min |m| per grid s, sibling example.
3. G-filter as a NO filter (G empty at all classes of Lambda(B)) + coverage of cheap filters (part c).
4. Part (b): candidate enumeration (exact trace identity a_1 = n - sum b_ij P_ij; Neville Markov invariants),
   input-specific caps from candidate Q's axis geometry; compare with observed descents.

## Log
