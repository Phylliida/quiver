import sys
sys.path.insert(0, 'src')
from qm import *
from collections import deque
def find_path(a, b, n, cap, unlabeled_target=True):
    tb = canon(b, n)
    prev = {a: None}; dq = deque([a])
    while dq:
        x = dq.popleft()
        if (canon(x, n) == tb) if unlabeled_target else (x == b):
            path = []
            while prev[x] is not None:
                x, k = prev[x]; path.append(k)
            return path[::-1]
        for k in range(n):
            y = mutate(x, k, n)
            if y not in prev and height(y) <= cap:
                prev[y] = (x, k); dq.append(y)
    return None
def show(a, path, n):
    x = a; print(' ', x, 'h', height(x))
    for k in path:
        x = mutate(x, k, n); print(' mu', k, x, 'h', height(x))
if __name__ == '__main__':
    a = (-2, -2, 2, -1, 1, -2); b = (-2, -1, 1, -2, 2, -2)
    p = find_path(a, b, 4, 11); print(p); show(a, p, 4)
