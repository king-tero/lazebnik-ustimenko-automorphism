#!/usr/bin/env python3
"""Build components from incidence and compare automorphism orders.

Run without arguments for the component counts. With --bliss, install
igraph 1.0.0. With --nauty, install pynauty 2.8.8.1. The latter check uses
only the smaller graphs, since its representation is dense.
"""
from argparse import ArgumentParser
from collections import deque
from math import prod

CASES = {2: [2, 3, 4, 5, 12, 13, 29, 61],
         3: [2, 3, 4, 5, 6, 7, 8, 9, 11],
         4: [2, 3, 4, 5, 6, 7, 8, 9],
         5: [2, 3, 4, 7], 7: [3, 4], 8: [2, 3, 4],
         9: [2, 3, 4], 16: [2, 3]}
BINARY_MODULUS = {2: 3, 4: 7, 8: 11, 16: 19}


def operations(q):
    if q == 9:  # a + 3b represents a + bi with i^2 = -1.
        def mul(a, b):
            x, y = divmod(a, 3)
            u, v = divmod(b, 3)
            return (y*v - x*u) % 3 + 3*((x*v + y*u) % 3)

        def sub(a, b):
            return (a % 3 - b % 3) % 3 + 3*((a//3 - b//3) % 3)
    elif q in BINARY_MODULUS:
        def mul(a, b):
            c = 0
            while b:
                if b & 1:
                    c ^= a
                b >>= 1
                a <<= 1
                if a & q:
                    a ^= BINARY_MODULUS[q]
            return c

        def sub(a, b):
            return a ^ b
    else:
        if q not in (3, 5, 7):
            raise ValueError(q)

        def mul(a, b):
            return (a*b) % q

        def sub(a, b):
            return (a-b) % q

    def table(f):
        return [[f(a, b) for b in range(q)] for a in range(q)]

    return table(mul), table(sub)


def component(k, q):
    mul, sub = operations(q)
    queue = deque()
    index = {}
    colors = []
    edges = []

    def vertex(side, coords):
        key = (side, tuple(coords))
        if key not in index:
            index[key] = len(index)
            colors.append(side)
            queue.append(key)
        return index[key]

    vertex(0, [0]*(k+1))
    while queue:
        side, u = queue.popleft()
        i = index[side, u]
        for label in range(q):
            v = [0, label] + [0]*(k-1)
            p, l = (u, v) if side == 0 else (v, u)
            v[2] = sub[mul[p[1]][l[1]]][u[2]]
            if k >= 3:
                v[3] = sub[mul[p[1]][l[2]]][u[3]]
            for j in range(4, k+1):
                rhs = mul[l[1]][p[j-2]] if j % 4 < 2 else mul[p[1]][l[j-2]]
                v[j] = sub[rhs][u[j]]
            h = vertex(1-side, v)
            if side == 0:
                edges.append((i, h))
    degrees = [0]*len(colors)
    for i, j in edges:
        degrees[i] += 1
        degrees[j] += 1
    if min(degrees) != q or max(degrees) != q:
        raise ArithmeticError((k, q, "regularity"))
    return colors, edges


def prediction(k, q):
    if q == 2:
        n = (k+1)//2 + 2
        size = 2 << (n-1).bit_length()
        return size, size, 2*size
    e = 2 if q == 9 else (q.bit_length()-1 if q % 2 == 0 else 1)
    side = q**(k-(k-2)//4-(q == 4 and k >= 4))
    stabilizer = e*(q-1)**2
    if (k, q) in {(3, 4), (4, 4), (4, 8)}:
        stabilizer = prod(2**e-2**i for i in range(e))**2
    if q == 3 and k in (3, 7):
        stabilizer = 16
    preserving = q*side*stabilizer
    flip = k % 4 != 3 or (k == 3 and q % 2 == 0)
    return 2*side, preserving, preserving*(1+flip)


def bliss(colors, edges):
    import igraph
    graph = igraph.Graph(len(colors), edges)
    return graph.count_automorphisms(color=colors), graph.count_automorphisms()


def nauty(colors, edges):
    import pynauty
    adj = {i: [] for i in range(len(colors))}
    for i, j in edges:
        adj[i].append(j)
        adj[j].append(i)
    parts = [{i for i, c in enumerate(colors) if c == s} for s in (0, 1)]

    def count(palette):
        graph = pynauty.Graph(len(colors), adjacency_dict=adj, vertex_coloring=palette)
        _, value, exponent, _, _ = pynauty.autgrp(graph)
        if exponent != 0 or value != int(value) or value >= 2**53:
            raise ArithmeticError((value, exponent))
        return int(value)
    return count(parts), count([])


def main():
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--bliss", action="store_true")
    mode.add_argument("--nauty", action="store_true")
    args = parser.parse_args()
    engine = bliss if args.bliss else nauty if args.nauty else None
    print("q k vertices" + (" preserving full" if engine else ""))
    for q, dimensions in CASES.items():
        for k in dimensions:
            expected = prediction(k, q)
            if engine == nauty and expected[0] > 8192:
                continue
            colors, edges = component(k, q)
            actual = (len(colors),)
            if engine:
                actual += engine(colors, edges)
            if actual != expected[:len(actual)]:
                raise ArithmeticError((k, q, actual, expected))
            print(q, k, *actual, flush=True)


if __name__ == "__main__":
    main()
