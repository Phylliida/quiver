"""Decide the two strict Euler inequalities under (C) in P11-REGULAR.md.

Call decide(euler, F, G, trace=events) with an optional list events.  The
matrix convention is E_ii = 1 and E_ij = -m_ij for i != j.  Each component
is considered independently.  The functions below only use integer data.
"""

from dataclasses import dataclass
from operator import index
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_cyclic import _acyclic, _negative_vectors
from p11_dynkin import optimum
from p11_slices import _finite_type, ma


def _components(m, vertices):
    labels = sorted(vertices)
    induced = [[m[i][j] for j in labels] for i in labels]
    return [{labels[j] for j in part} for part in ma.components(ma.sym(induced))]


def _active(m, row, vertices, marks):
    """G-activity at any marked vertex. Transpose first for an F-test."""
    marked = vertices & marks
    if not marked or all(row[i] >= 0 for i in vertices):
        return False
    if any(row[i] < 0 for i in marked):
        return True
    return any(any(vector[i] for i in marked) for vector in _negative_vectors(m, row, vertices))


def _signs(row):
    return ({i for i, x in enumerate(row) if x > 0},
            {i for i, x in enumerate(row) if x < 0})


@dataclass
class _State:
    m: list
    f: list
    g: list

    @property
    def vertices(self):
        return set(range(len(self.m)))

    def restrict(self, part):
        labels = sorted(part)
        m = [[self.m[i][j] for j in labels] for i in labels]
        return _State(m, [self.f[i] for i in labels], [self.g[i] for i in labels])

    def dual(self):
        return _State(ma.transpose(self.m), self.g, self.f)

    def f_active(self, vertices, marks):
        return _active(ma.transpose(self.m), self.f, vertices, marks)

    def g_active(self, vertices, marks):
        return _active(self.m, self.g, vertices, marks)

    def reflect_sink(self, u):
        assert self.f[u] == -1 and self.g[u] == 0 and not any(self.m[u])
        m = [row.copy() for row in self.m]
        f = self.f.copy()
        for i in self.vertices - {u}:
            f[i] -= m[i][u]
            m[u][i], m[i][u] = m[i][u], 0
        f[u] = 1
        return _State(m, f, self.g)

    def bypass(self, u, *, incoming):
        """Delete u, transporting f via the specified combined isomorphism."""
        assert self.f[u] == -1 and self.g[u] == 0
        keep = sorted(self.vertices - {u})
        m = [[self.m[i][j] + self.m[i][u] * self.m[u][j] for j in keep] for i in keep]
        f = [self.f[i] - (self.m[i][u] if incoming else self.m[u][i]) for i in keep]
        return _State(m, f, [self.g[i] for i in keep])


def _side_passes(m, mark, side, weights):
    """Can a witness meeting the source mark have gain greater than one?"""
    labels = sorted(side)
    # Dualize the attachment to the common sink used by optimum.
    euler = [[int(i == j) - m[j][i] for j in labels] for i in labels]
    if not _finite_type(euler):
        return True  # Each component of this side meets the weighted bundle.
    exits = [m[mark][i] for i in labels]
    objective = [-weights[i] for i in labels]
    value, _ = optimum(euler, exits, objective)
    return value < -1


def _arm(m, tree, mark, opposite):
    """Walk from the mark towards the first opposite attachment in a Dynkin tree.

    Return None if a connecting path omits a vertex (rule 1). Otherwise
    return the multiplicity of the last bundle and the backward-edge flag.
    """
    current = mark
    unseen = tree - {mark}
    backward = False
    while not m[current][opposite]:
        steps = [j for j in unseen if m[current][j] or m[j][current]]
        if len(steps) != 1:
            return None
        target = steps[0]
        backward |= m[target][current] > 0
        unseen.remove(target)
        current = target
    if unseen:
        return None
    return m[current][opposite], backward


def _two_reflections(state, u, v, trace):
    """Here u is a sink, v is a nonadjacent source and both rows are normalized."""
    reflected = state.reflect_sink(u).dual().reflect_sink(v).dual()
    m = reflected.m
    r = [max(-a, 0) for a in reflected.f]
    s = [max(-a, 0) for a in reflected.g]
    left, right, neutral = set(), set(), []
    for part in _components(m, state.vertices - {u, v}):
        meets_r = any(r[i] for i in part)
        meets_s = any(s[i] for i in part)
        if meets_r and meets_s:
            trace.append('common component')
            return True
        if meets_r:
            left.update(part)
        elif meets_s:
            right.update(part)
        else:
            neutral.append(part)
    if not left or not right:
        trace.append('empty bundle')
        return False
    left_ok = _side_passes(m, u, left, r)
    right_ok = _side_passes(ma.transpose(m), v, right, s)
    left_to_v = any(m[i][v] for i in left)
    u_to_right = any(m[u][i] for i in right)
    if (left_ok and u_to_right) or (right_ok and left_to_v):
        trace.append('rank-two join')
        return True
    if not left_to_v and not u_to_right:
        trace.append('neutral connector')
        return left_ok and right_ok and any(
            any(m[u][i] for i in part) and any(m[i][v] for i in part) for part in neutral)
    if not left_to_v or not u_to_right:
        trace.append('missing side witness')
        return False

    assert not left_ok and not right_ok and sum(r) == sum(s) == 1
    t_arm = _arm(m, left, r.index(1), v)
    w_arm = _arm(ma.transpose(m), right, s.index(1), u)
    if t_arm is None or w_arm is None:
        trace.append('proper tree path')
        return True
    p, t_back = t_arm
    q, w_back = w_arm
    meets_u = any(m[u][i] for part in neutral for i in part)
    meets_v = any(m[i][v] for part in neutral for i in part)
    trace.append('two paths')
    return (t_back and (q >= 2 or meets_u)) or (w_back and (p >= 2 or meets_v))


def _reduce(state, u, trace):
    """A pure unit negative at u. Return a decision or the unique next state."""
    assert state.f[u] == -1 and state.g[u] == 0
    excess = [state.m[i][u] - max(0, state.f[i]) for i in state.vertices]
    assert min(excess) >= 0
    if not any(excess):
        trace.append('prescribed bypass')
        if not any(state.m[u]):
            return False
        return state.bypass(u, incoming=False)
    if any(state.m[u]):
        trace.append('extra input test')
        bypass = state.bypass(u, incoming=True)
        positive, negative = _signs(bypass.f)
        assert not positive
        return bypass.g_active(bypass.vertices, negative)
    trace.append('reflect sink')
    return state.reflect_sink(u)


def _pending(state, u, trace):
    """One-direction overlap immediately after its sink reflection."""
    vertices = state.vertices - {u}
    _, a = _signs(state.f)
    _, b = _signs(state.g)
    if state.g_active(vertices, a):
        trace.append('reflected deletion test')
        return True
    left = set()
    for part in _components(state.m, vertices):
        if part & a:
            left.update(part)
    if not (left & b):
        trace.append('reflected cut vertex')
        return (state.f_active(left | {u}, {u}) and
                state.g_active(state.vertices - left, {u}))
    # The boundary lemma gives a unique negative v of G, now with u -> v.
    v, = b
    assert state.g[v] == -1 and state.m[u][v] > 0
    trace.append('pending dual')
    return _reduce(state.dual(), v, trace)


def _shared_positive(state, i, a, j, b, trace):
    """Return True for gluing, or a pure negative endpoint for reduction."""
    if len(a) == 1:
        u, = a
        if state.f[u] == -1 and state.g[u] == 0:
            return _reduce(state, u, trace)
    if len(b) == 1:
        v, = b
        if state.g[v] == -1 and state.f[v] == 0:
            trace.append('dual')
            return _reduce(state.dual(), v, trace)
    # Failure to find a pure unit negative forces both tests at any shared
    # positive h to pass. Check those tests explicitly on the two sides.
    assert not (i & b or a & j)
    h = min(i & j)
    left, right = {h}, {h}
    for part in _components(state.m, state.vertices - i - j):
        if part & a:
            left.update(part)
        if part & b:
            right.update(part)
    assert left & right == {h}
    trace.append('glue shared positive')
    return state.f_active(left, {h}) and state.g_active(right, {h})


def _step(state, trace):
    i, a = _signs(state.f)
    j, b = _signs(state.g)
    if not a or not b:
        trace.append('empty negative set')
        return False
    if a & b:
        trace.append('common negative')
        return True
    if i & b and a & j:
        trace.append('two overlap directions')
        return bool(a - j or b - i)
    if (state.f_active(state.vertices - j, b) or state.g_active(state.vertices - i, a)):
        trace.append('deletion test')
        return True
    if not i or not j:
        trace.append('exhausted one-sign tests')
        return False
    if i & j:
        trace.append('common positive')
        return _shared_positive(state, i, a, j, b, trace)
    if i & b or a & j:
        trace.append('one overlap direction')
        if a & j:
            trace.append('dual')
            state = state.dual()
            a = b
        u, = a
        if not any(state.m[u]):
            if all(state.m[h][u] == max(state.f[h], 0) for h in state.vertices):
                trace.append('no extra input at sink')
                return False
            trace.append('reflect for pending step')
            return _pending(state.reflect_sink(u), u, trace)
        return _reduce(state, u, trace)

    left_active = state.f_active(state.vertices - j, i)
    right_active = state.g_active(state.vertices - i, j)
    if left_active or right_active:
        trace.append('both active' if left_active and right_active else 'one active')
        return left_active and right_active
    u, = a
    v, = b
    assert state.f[u] == state.g[v] == -1
    if state.m[u][v] or state.m[v][u]:
        trace.append('adjacent endpoints')
        return True
    if any(state.m[u]):
        return _reduce(state, u, trace)
    if any(row[v] for row in state.m):
        trace.append('dual')
        return _reduce(state.dual(), v, trace)
    trace.append('two reflections')
    return _two_reflections(state, u, v, trace)


def _validate(state):
    vertices = state.vertices
    if not _acyclic(state.m, vertices):
        raise ValueError('Expected an acyclic quiver')
    for i in vertices:
        for j in vertices:
            if i == j:
                continue
            lower = (max(state.f[i], 0) * max(-state.f[j], 0) +
                     max(-state.g[i], 0) * max(state.g[j], 0))
            if state.m[i][j] < lower:
                raise ValueError(f'Condition (C) fails at {i} -> {j}')


def decide(euler, F, G, *, trace=None):
    """Decide if an exceptional module has F < 0 and G < 0 under (C).

    The optional trace list records the decisions in execution order.
    Invalid inputs, including violations of (C), raise ValueError.
    """
    n = len(euler)
    if any(len(row) != n for row in (*euler, F, G)):
        raise ValueError('Expected a square Euler matrix and two compatible rows')
    m = [[int(i == j) - index(x) for j, x in enumerate(row)] for i, row in enumerate(euler)]
    if any(m[i][i] or min(m[i]) < 0 for i in range(n)):
        raise ValueError('Expected Euler diagonal one and nonpositive off-diagonal entries')
    initial = _State(m, list(map(index, F)), list(map(index, G)))
    _validate(initial)
    events = [] if trace is None else trace
    for component in _components(m, initial.vertices):
        state = initial.restrict(component)
        while True:
            answer = _step(state, events)
            if isinstance(answer, bool):
                if answer:
                    return True
                break
            # A same-order restart can only clear all common positives.
            if len(answer.m) == len(state.m):
                assert _signs(state.f)[0] & _signs(state.g)[0]
                assert not (_signs(answer.f)[0] & _signs(answer.g)[0])
            _validate(answer)
            state = answer
    return False
