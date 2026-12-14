"""Regression checks for dyadic descent and the full quiver decision procedure."""

import unittest

if __package__:
    from . import mutation_acyclic_dyadic as dyadic
else:
    import mutation_acyclic_dyadic as dyadic


class DyadicTests(unittest.TestCase):
    def test_close_double_edge(self):
        # The two roots of height k+3 and k+1 take k/2+1 raw reflections.
        k = 2**1024
        U = [[1, -k-2, k], [0, 1, -2], [0, 0, 1]]
        V = dyadic.dyadic_descent(U, [1, k+3, -k-1])
        self.assertEqual(V, [[1, 0, -2], [0, 1, -2], [0, 0, 1]])

    def test_flip_then_restart(self):
        V = dyadic.dyadic_descent([[1, 3], [0, 1]], [4, 11])
        self.assertEqual(V, [[1, -3], [0, 1]])

    def test_orthogonal_swap(self):
        U = [[1, 0, 1], [0, 1, 0], [0, 0, 1]]
        V = dyadic.dyadic_descent(U, [1, 3, 3])
        self.assertEqual(V, [[1, 0, 0], [0, 1, -1], [0, 0, 1]])

    def test_converging_arrows_at_endpoint(self):
        # Both sources reach the sink. Neither reaches the other.
        for k in (10, 2**128):
            with self.subTest(k=k):
                self.assertTrue(dyadic.decide(dyadic.ma.from_upper([k+2, -k, 2])))

    def test_sign_test_alone_is_insufficient(self):
        quiver = dyadic.ma.from_upper([1, 2, -2, 0, -2, 2])
        self.assertIsNotNone(dyadic._select(quiver))
        self.assertFalse(dyadic.decide(quiver))

    def test_source_game_and_components(self):
        triangle = dyadic.ma.from_upper([1, -1, 1])
        self.assertTrue(dyadic._extension_succeeds(triangle))
        markov = dyadic.ma.from_upper([2, -2, 2])
        joint = [row + [0]*3 for row in triangle] + [[0]*3 + row for row in markov]
        self.assertFalse(dyadic.decide(joint))
        self.assertTrue(dyadic.decide([]))
        with self.assertRaises(ValueError):
            dyadic.decide([[0, 1], [1, 0]])


if __name__ == '__main__':
    unittest.main()
