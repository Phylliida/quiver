\\ E17a: the three pairs of 9-vertex tree quivers of Fomin-Neville (arXiv 2406.03604, Figure "9-vertex-trees-3") whose cosquares are GL(9,Z)-conjugate.
\\ Question in the paper: are they distinguished by the integral congruence classes of the unipotent companions?
read("src/e17_congr_general.gp");
CERTIFY = 1;
UT(n, E) = { my(U = matid(n)); for(k=1, #E, U[vecmin(E[k]), vecmax(E[k])] = -1); U };
T1L = UT(9, [[1,2],[1,3],[1,4],[1,5],[5,6],[6,7],[7,8],[8,9]]);
T1R = UT(9, [[1,2],[2,3],[3,4],[4,5],[5,6],[2,7],[4,8],[5,9]]);
T2L = UT(9, [[1,2],[2,3],[3,4],[4,5],[5,6],[2,7],[2,8],[8,9]]);
T2R = UT(9, [[1,2],[2,3],[3,4],[4,5],[5,6],[3,7],[4,8],[5,9]]);
T3L = UT(9, [[1,2],[2,3],[3,4],[4,5],[2,6],[2,7],[7,8],[8,9]]);
T3R = UT(9, [[1,2],[2,3],[3,4],[4,5],[5,6],[2,7],[3,8],[8,9]]);
P = [[T1L,T1R],[T2L,T2R],[T3L,T3R]];
{for(i=1, 3,
  print("=== pair ", i, ":  Alexander polynomials ", factor(charpoly(cosq(P[i][1]))), "   equal: ", charpoly(cosq(P[i][1])) == charpoly(cosq(P[i][2])));
  r = congrG(P[i][1], P[i][2]);
  print("result ", r[1]);
  if(r[1] == 1, print("g = ", r[2])))}
