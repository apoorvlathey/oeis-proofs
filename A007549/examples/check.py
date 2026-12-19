"""Finite checks for A007549. Run with Python 3.10 or newer.

The graph test visits every labelled simple graph, independently of the
insertion argument. The larger checks use integer arithmetic throughout.
No input files or third-party packages are needed. With one nonnegative
decimal argument J, print only b(J) without constructing earlier terms.
"""

import sys
from collections import Counter
from decimal import Decimal
from itertools import combinations

LAST_GRAPH = 6
LAST_ROW = 21


def check(actual, expected, context):
    if actual != expected:
        raise AssertionError(f"{context}: got {actual}, expected {expected}")


def kurkov(size):
    """The formula as printed, including both factors of (1 - R)."""
    b = [1]
    for n in range(1, size):
        length = n.bit_length() - 1
        f = n - 2**length
        value = (length + 2) * b[f]
        for k in range(length):
            zero = 1 - (n // 2**k % 2)
            value += zero * b[f + 2**k * zero]
        b.append(value)
    return b


def triangle(last):
    """A078341. Entry k of the row for n counts graphs with k blocks."""
    row = [1]
    for n in range(1, last + 1):
        yield row
        row = [0] + [
            k * old + n * row[k - 1]
            for k, old in enumerate(row[1:] + [0], 1)
        ]


def distances(adj, vertices):
    """Distances from the smallest label within the induced subgraph."""
    start = min(vertices)
    depth = {start: 0}
    queue = [start]
    for u in queue:
        for v in adj[u] & vertices:
            if v not in depth:
                depth[v] = depth[u] + 1
                queue.append(v)
    return depth


def clique_blocks(adj, subsets):
    """Find the maximal connected induced subgraphs without a cut vertex.

    Subsets are visited in decreasing size, including pairs for bridges.
    A single noncomplete block disqualifies the graph.
    """
    blocks = []
    for s in subsets:
        if any(s <= old for old in blocks):
            continue
        if len(distances(adj, s)) < len(s):
            continue
        if any(len(distances(adj, s - {v})) < len(s) - 1 for v in s):
            continue
        if any(not (s - {v} <= adj[v]) for v in s):
            return None
        blocks.append(s)
    return blocks


def exhaustive(n):
    """Count both masks by direct graph enumeration, rooted at label 1."""
    vertices = frozenset(range(1, n + 1))
    pairs = list(combinations(sorted(vertices), 2))
    subsets = [
        frozenset(group)
        for size in range(n, 1, -1)
        for group in combinations(sorted(vertices), size)
    ]
    principal, secondary = Counter(), Counter()
    for edge_mask in range(1 << len(pairs)):
        adj = {v: set() for v in vertices}
        for index, (u, v) in enumerate(pairs):
            if (edge_mask >> index) & 1:
                adj[u].add(v)
                adj[v].add(u)
        depth = distances(adj, vertices)
        if len(depth) != n:
            continue
        # u < v on the list of pairs. Within one level the labels are free.
        if any(depth[u] > depth[v] for u, v in pairs if v in adj[u]):
            continue
        blocks = clique_blocks(adj, subsets)
        if blocks is None:
            continue
        maxima = {max(block) for block in blocks}
        check(len(maxima), len(blocks), "distinct block maxima")
        check(n in maxima, True, "maximum n")
        special = [block for block in blocks if {1, 2} <= block]
        check(len(special), 1, "block containing edge {1,2}")
        principal[sum(1 << (v - 2) for v in maxima - {n})] += 1
        secondary[sum(1 << (v - 3) for v in maxima - {max(special[0])})] += 1
    return principal, secondary


def rook(weights):
    """Extract squarefree coefficients of the product of c[k] + u[0] + ... + u[k].

    Each monomial is indexed by its variable set. A repeated variable can
    never yield a squarefree term, so such products may be discarded.
    """
    coefficients = {0: 1}
    for k, weight in enumerate(weights):
        updated = Counter()
        for monomial, value in coefficients.items():
            updated[monomial] += weight * value
            for i in range(k + 1):
                variable = 1 << i
                if not monomial & variable:
                    updated[monomial | variable] += value
        coefficients = updated
    full = (1 << len(weights)) - 1
    return [coefficients[full ^ mask] for mask in range(full + 1)]


def weighted(weights):
    """Generalized leading-bit recurrence with a prescribed level multiplier."""
    values = [1]
    for k, weight in enumerate(weights):
        upper = [
            weight * values[j] + sum(
                values[j | (1 << i)] for i in range(k) if not j & (1 << i)
            )
            for j in range(1 << k)
        ]
        values.extend(upper)
    return values


def single(j, weights=None):
    """Return the coefficient for mask j, using O(m²) arithmetic and O(m) integers.

    By default use the m = j.bit_length() ordinary weights 2, ..., m+1.
    For explicit weights, m is their length and the mask may have leading zeros.
    """
    if weights is None:
        weights = range(2, j.bit_length() + 2)
    if j < 0 or j.bit_length() > len(weights):
        raise ValueError("the mask must fit in the specified number of bits")

    # d[r] records the total weight with r required rows still unused.
    # Every such row is available to all later columns.
    d = [1]
    for k, weight in enumerate(weights):
        new_row = 1 - ((j >> k) & 1)
        updated = [0] * (len(d) + new_row)
        for r, value in enumerate(d):
            h = r + new_row
            updated[h] += weight * value
            if h:
                updated[h - 1] += h * value
        d = updated
    return d[0]


def main():
    b = kurkov(2 ** (LAST_ROW - 2))
    prefix = [1, 1, 3, 14, 89, 716, 6967, 79524, 1041541]
    for n, row in enumerate(triangle(LAST_ROW), 1):
        if n <= len(prefix):
            check(sum(row), prefix[n - 1], f"A007549 prefix at n={n}")
        if n == 1:
            continue
        size = 2 ** (n - 2)
        by_blocks = [0] * n
        for mask in range(size):
            by_blocks[1 + mask.bit_count()] += b[mask]
        check(by_blocks, row, f"block polynomial at n={n}")
        check(sum(b[:size]), sum(row), f"Kurkov sum at n={n}")
        if n <= LAST_GRAPH:
            expected = Counter(dict(enumerate(b[:size])))
            principal, secondary = exhaustive(n)
            check(principal, expected, f"principal mask at n={n}")
            check(secondary, expected, f"secondary mask at n={n}")
            print(f"n={n}: graph count={sum(row)}, both mask counts agree with {b[:size]}")
    print(f"All simple graphs checked for n=2..{LAST_GRAPH}.")
    print(f"All row coefficients and sums agree for n=2..{LAST_ROW}.")

    sample = [3, 0, 5, 2, 1, 7, 3, 8, 4, 9, 6, 2]
    for m in range(len(sample) + 1):
        ordinary = range(2, m + 2)
        custom = sample[:m]
        plain = rook(ordinary)
        varied = rook(custom)
        check(plain, b[:2**m], f"rook product at m={m}")
        check(varied, weighted(custom), f"weighted product at m={m}")
        for j in range(2**m):
            check(single(j), plain[j], f"ordinary index {j}")
            check(single(j, ordinary), plain[j], f"padded mask {j} at m={m}")
            check(single(j, custom), varied[j], f"weighted mask {j} at m={m}")
    print(f"Rook products and single-index evaluations checked for m=0..{len(sample)}.")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        main()
    elif len(sys.argv) == 2 and sys.argv[1].isascii() and sys.argv[1].isdecimal():
        # Exact decimal conversions also work for results longer than 4300 digits.
        print(Decimal(single(int(Decimal(sys.argv[1])))))
    else:
        raise SystemExit("expected a single nonnegative decimal index or no arguments")
