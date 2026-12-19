"""Compare weighted word sums with independent counting algorithms and power series.

Run without arguments for all checks, or give p q n to inspect one row.
Requires only the Python 3.9+ standard library.
"""

import argparse

MAX_N = 19
GRID_N = 12
GRID = range(-3, 5)
TARGETS = {
    (2, 1): ("A006318", 0),
    (2, 2): ("A115197", 0),
    (3, 1): ("A108524", 1),
    (3, 3): ("A116867", 0),
}


def compare(label, actual, expected, start=0):
    if len(actual) != len(expected):
        raise ValueError(f"{label}: different lengths {len(actual)} and {len(expected)}")
    for i, (a, b) in enumerate(zip(actual, expected), start):
        if a != b:
            raise ValueError(f"{label}: mismatch at {i}, computed {a}, expected {b}")


def binary_terms(p, q, count):
    """Apply the two branches of A347205 directly, with the initial 0 separate."""
    b = [1]
    for k in range(1, count):
        h = k // 2
        if k % 2 == 1:
            b.append(b[h])
        else:
            least = h & -h
            b.append(p * b[h] + q * b[h - least])
    return b


def binary_sums(p, q, n):
    b = binary_terms(p, q, 1 << n)
    return [sum(b[:1 << j]) for j in range(n + 1)]


def schroeder(n):
    """Count paths with E, N, NE steps to (x,y) with y <= x."""
    paths = [[0] * (n + 1) for _ in range(n + 1)]
    paths[0][0] = 1
    for x in range(1, n + 1):
        paths[x][0] = 1
        for y in range(1, x + 1):
            paths[x][y] = paths[x - 1][y] + paths[x][y - 1] + paths[x - 1][y - 1]
    return [paths[x][x] for x in range(n + 1)]


def dyck(m, n):
    """Count nonnegative walks by height, coloring rises from positive height."""
    heights = [1]
    returns = [1]
    for step in range(1, 2 * n + 1):
        following = [0] * (step + 1)
        for h, count in enumerate(heights):
            following[h + 1] += count * (m if h > 0 else 1)
            if h > 0:
                following[h - 1] += count
        heights = following
        if step % 2 == 0:
            returns.append(heights[0])
    return returns


def dyck_pairs(counts):
    return [
        sum(counts[k] * counts[n - k] for k in range(n + 1))
        for n in range(len(counts))
    ]


def plane_trees(n):
    """Count ordered rooted trees by generators, returning indices 1 through n.

    forest[r][g] counts ordered lists of r trees with g generators in total.
    Each tree needs at least one generator. For a root with r >= 2 children,
    every child has fewer generators than the whole tree.
    """
    forest = [[0] * (n + 1) for _ in range(n + 1)]
    trees = forest[1]
    for g in range(1, n + 1):
        for r in range(2, g + 1):
            forest[r][g] = sum(
                trees[h] * forest[r - 1][g - h] for h in range(1, g - r + 2)
            )
        # A leaf, a unary root, or an ordered list of two or more children.
        trees[g] = int(g == 1) + trees[g - 1] + sum(
            forest[r][g] for r in range(2, g + 1)
        )
    return trees[1:]


def series_sums(p, q, n):
    """Extract S modulo x^(n+1) by finite series arithmetic.

    G = x(1+pG)(1+qG) has G(0)=0.
    S(1+(p-1)G)(1+(q-1)G) = (1+pG)(1+qG).
    The multiplier of S has constant coefficient 1, so no division is needed.
    """
    one = [1] + [0] * n

    def factor(a, g):
        return [one[i] + a * g[i] for i in range(n + 1)]

    def product(a, b):
        return [sum(a[i] * b[j - i] for i in range(j + 1)) for j in range(n + 1)]

    def numerator(g):
        return product(factor(p, g), factor(q, g))

    # Each iteration fixes at least one more coefficient of G.
    g = [0] * (n + 1)
    for _ in range(n):
        g = [0] + numerator(g)[:n]
    d = numerator(g)
    compare(f"kernel p={p}, q={q}", g, [0] + d[:n])
    denominator = product(factor(p - 1, g), factor(q - 1, g))
    s = []
    for j in range(n + 1):
        s.append(d[j] - sum(denominator[i] * s[j - i] for i in range(1, j + 1)))
    compare(f"series product p={p}, q={q}", product(denominator, s), d)
    return s


def check_all():
    d2, d3 = dyck(2, MAX_N), dyck(3, MAX_N)
    objects = {
        "A006318": schroeder(MAX_N),
        "A108524": plane_trees(MAX_N + 1),
        "A115197": dyck_pairs(d2),
        "A116867": dyck_pairs(d3),
    }
    for (p, q), (name, first) in TARGETS.items():
        values = binary_sums(p, q, MAX_N)
        compare(name + " object counts", values, objects[name], first)
        compare(name + " series", series_sums(p, q, MAX_N), values)
        print(f"PASS ({p},{q}) {name}, n=0..{MAX_N}, target indices {first}..{first + MAX_N}")
        print(f"  Binary sums, object counts and series agree. First five values {values[:5]}")
    for p in GRID:
        for q in GRID:
            compare(f"grid p={p}, q={q}", series_sums(p, q, GRID_N), binary_sums(p, q, GRID_N))
    print(f"PASS binary vs series at {len(GRID)**2} pairs p,q in [{min(GRID)}, {max(GRID)}], n=0..{GRID_N}")


def show_row(p, q, n):
    values = binary_terms(p, q, 1 << n)
    print(f"p={p}, q={q}, n={n}")
    for k, score in enumerate(values):
        word = format(k, f"0{n}b") if n else "(empty)"
        print(f"{word}  {score}")
    print(f"Total = {sum(values)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("row", type=int, nargs="*", help="optional p q n, with 0 <= n <= 12")
    args = parser.parse_args()
    if not args.row:
        check_all()
    elif len(args.row) == 3 and 0 <= args.row[2] <= 12:
        show_row(*args.row)
    else:
        parser.error("give no arguments or three integers p q n with 0 <= n <= 12")
