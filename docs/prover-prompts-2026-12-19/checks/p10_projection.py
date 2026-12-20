"""Exact forward projection for P10. The starting order must have TP windings.

An instance records the whole set of reachable classes after a prefix.
Run each connected component separately. All indices are zero-based.
"""
from dataclasses import dataclass

from tlp_orders import mut


@dataclass
class Projection:
    matrix: list[list[int]]
    degrees: list[list[int]]
    bounds: list[list[int]]

    @classmethod
    def start(cls, matrix, order):
        n = len(matrix)
        positions = {v: i for i, v in enumerate(order)}
        degrees = [[int(matrix[i][j] > 0 and positions[i] > positions[j])
                    for j in range(n)] for i in range(n)]
        return cls([list(map(int, row)) for row in matrix], degrees, [[0] * n for _ in range(n)])

    def step(self, k):
        """Return the successor projection, or None if every lift stalls at k."""
        matrix, g, d = self.matrix, self.degrees, self.bounds
        vertices = range(len(matrix))
        incoming = [i for i in vertices if matrix[i][k] > 0]
        outgoing = [i for i in vertices if matrix[k][i] > 0]
        costs = {k: 0}
        costs.update((i, g[i][k]) for i in incoming)
        costs.update((i, -g[k][i]) for i in outgoing)

        to_new = [min(d[i][j] + cost for j, cost in costs.items()) for i in vertices]
        if any(to_new[j] + 1 < cost for j, cost in costs.items()):
            return None
        from_new = [min(1 - cost + d[i][j] for i, cost in costs.items()) for j in vertices]
        result = [[min(d[i][j], to_new[i] + from_new[j]) for j in vertices] for i in vertices]
        for i in vertices:
            result[i][k] = to_new[i]
        result[k] = from_new
        result[k][k] = 0

        new_matrix = mut(matrix, k)
        new_degrees = [[0] * len(matrix) for _ in vertices]
        # Use column zero as a reachable reference, fixing the translation.
        shift = [row[0] for row in result]
        for i in vertices:
            for j in vertices:
                delta = shift[j] - shift[i]
                result[i][j] += delta
                if new_matrix[i][j] <= 0:
                    continue
                if i == k:
                    degree = 1 - g[j][k]
                elif j == k:
                    degree = -g[k][i]
                elif matrix[i][j] > 0:
                    degree = g[i][j]
                else:
                    degree = g[i][k] + g[k][j]
                new_degrees[i][j] = degree + delta
        return Projection(new_matrix, new_degrees, result)

    def accepts(self):
        """Some reachable order is linearly proper at all vertices at once."""
        matrix, g = self.matrix, self.degrees
        vertices = range(len(matrix))
        dist = [row.copy() for row in self.bounds]
        for k in vertices:
            incoming = [i for i in vertices if matrix[i][k] > 0]
            outgoing = [j for j in vertices if matrix[k][j] > 0]
            for i in incoming:
                for j in outgoing:
                    dist[j][i] = min(dist[j][i], 1 - g[i][k] - g[k][j])
        for k in vertices:
            for i in vertices:
                for j in vertices:
                    dist[i][j] = min(dist[i][j], dist[i][k] + dist[k][j])
                    if i == j and dist[i][j] < 0:
                        return False
        return True
