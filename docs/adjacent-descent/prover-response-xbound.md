**Theorem X is false for the grid in §1.** For the complete upper-labelled acyclic quiver with all multiplicities \(2\), the identity order belongs to \(O^+\), but every admissible grid functional satisfies
\[
X(U,\psi)\ \ge\ \left\lfloor\frac{n-3}{2}\right\rfloor\log_2\rho-2,
\qquad \rho>2^n.
\]
Here \(s=2\), so this quadratic lower bound contradicts the proposed \(C\,n(s+1)\) for every absolute \(C\).

### 1. The quiver and its Perron order

Take \(n\ge 8\) and \(b_{ij}=2\) for \(i<j\), with \(B\) skew-symmetric. In the identity order \(U\) has \(-2\) in every strictly upper-triangular entry. The right eigenvector equation \(cx=tx\), equivalently \((tU+U^{\mathsf T})x=0\), reads
\[
(1+t)x_i=2\sum_{j<i}x_j+2t\sum_{j>i}x_j.
\]
Subtracting consecutive equations gives \((3t+1)x_{i+1}=(t+3)x_i\). Thus, for \(t>1\), put \(d(t)=(t+3)/(3t+1)\). The vector \(x_i=d(t)^{i-1}\) is an eigenvector precisely when the first equation holds, which by summing the geometric progression is equivalent to
\[
t\,d(t)^n=1.
\]
At \(t=2^n\) the left side is less than one since \(d(t)<1/2\) for \(t>5\). At \(t=3^n\) it is greater than one since \(d(t)>1/3\). Thus the quiver is wild, and its maximal-modulus real Perron eigenvalue from §1 satisfies \(\rho>2^n\). Write \(d=d(\rho)\), so that \(d^n=\rho^{-1}\), and take \(x_i=d^{i-1}\).

Let \(F\) reverse the coordinate order. Since \(FUF=U^{\mathsf T}\), we have \(FcF=c^{-1}\). Hence \(y=Fx\) is a right \(\rho^{-1}\)-eigenvector, and \(\ell=y^{\mathsf T}U\) is a left \(\rho\)-eigenvector: transposing \(U^{\mathsf T}y=-\rho^{-1}Uy\) gives \(\ell c=\rho\ell\). Its entries are
\[
\ell_i=d^{n-i}\frac{1-3d+2d^i}{1-d}.
\]
Since \(1-3d=-8/(3\rho+1)\), the sign is positive precisely when \(d^i>4/(3\rho+1)\). For \(i<n\) we have \(d^i\ge d^{n-1}>2/\rho\), whereas \(d^n=1/\rho<4/(3\rho+1)\). Thus the signs are \(+,\ldots,+,-\). This gives \(\mathrm{StOk}(U,\operatorname{sgn}\ell)\): all upper entries are negative and no minus precedes a plus. The identity order also lies in \(\Lambda(B)\), because all arrows point upwards, so every cycle has winding zero and none is oriented. This verifies the required membership in \(O^+\).

### 2. The imbalance holds for every pair of grid rows

Set \(A_+=\operatorname{adj}(\rho I-c)\) and \(A_-=\operatorname{adj}(\rho^{-1}I-c)\). With the **unnormalized adjugates specified in §1**, the exact identity is
\[
A_-=-\rho^{2-n} F A_+ F. \tag{1}
\]
Indeed,
\[
\rho^{-1}I-c=(-\rho^{-1}c)\,F(\rho I-c)F.
\]
The first factor has determinant \(\rho^{-n}\), since \(\det c=(-1)^n\), and hence adjugate \(-\rho^{1-n}c^{-1}\). Taking adjugates in reverse order and using \((FA_+F)c^{-1}=\rho FA_+F\) gives (1).

The matrix \(A_+\) is nonzero and all its columns are proportional to \(x\), since \(\rho I-c\) has nullity one. Therefore all rows are nonzero and their infinity norms are proportional to \(x_i=d^{i-1}\). By (1), **any** choices of row indices satisfy
\[
\frac{\|\lambda_-^{(r_-)}\|_\infty}{\|\lambda_+^{(r_+)}\|_\infty}
\le \rho^{2-n}\frac{\max_i x_i}{\min_i x_i}
=\rho^{2-n}d^{-(n-1)}
<\rho^{3-n}. \tag{2}
\]
The grid multipliers cannot compensate for this: \(s_j\ge 1\) multiplies the larger term and \(s_j^{-1}\) multiplies the smaller one.

### 3. A real root of small height relative to the start

Fix any grid point and abbreviate
\[
H_+=s_j\|\lambda_+^{(r_+)}\|_\infty,\qquad
H_-=s_j^{-1}\|\lambda_-^{(r_-)}\|_\infty,\qquad
m=\left\lfloor\frac{n-3}{2}\right\rfloor .
\]
By (2), \(H_-\le \rho^{-2m}H_+\). Regardless of both grid signs,
\[
\max_a|\psi(e_a)|\ge H_+-H_-\ge H_+/2.
\]
On the other hand \(c^{-m}e_1\) is a real root, since \(c\) is a product of the generating reflections. Applying the left eigenvector equations gives
\[
|\psi(c^{-m}e_1)|\le \rho^{-m}H_+ +\rho^m H_-
\le 2\rho^{-m}H_+ .
\]
If \(\psi\) is admissible, the minimum simple height is at most this absolute height: one of \(c^{-m}e_1,-c^{-m}e_1\) is a \(\psi\)-positive root, hence a nonzero nonnegative integer combination of its simple roots. Consequently
\[
X(U,\psi)\ge \log_2\!\left(\frac{H_+/2}{2\rho^{-m}H_+}\right)
=m\log_2\rho-2.
\]
This applies in particular to every admissible \(\delta\)-good grid choice.

No estimates from §3 are used. The obstruction is the relative normalization in (1): independently rescaling the two adjugate eigendirections could remove the factor \(\rho^{2-n}\), but that would change the grid and hence the theorem.
