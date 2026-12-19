"""Independent checks of word normalization and orientation. Python 3.9+."""
from functools import lru_cache
from itertools import product


def require(actual, expected, case):
    if actual != expected:
        raise ValueError(f"{case}: obtained {actual}, expected {expected}")


def check(p, q, depth):
    # Direct arithmetic definition. No matrix reductions.
    weights = [1]
    for n in range(1, 1 << depth):
        h, bit = divmod(n, 2)
        if bit:
            weights.append(weights[h])
        else:
            power = 1
            while h % (power * 2) == 0:
                power *= 2
            weights.append(p * weights[h] + q * weights[h - power])

    # Replace the leftmost adjacent 10 as D* E* = p D* + q E*.
    @lru_cache(None)
    def reduce_left(w):
        i = w.find("10")
        if i < 0:
            return 1
        a, b = w[:i], w[i+2:]
        return p * reduce_left(a + "1" + b) + q * reduce_left(a + "0" + b)

    # Open-boundary recurrence with the 1993 polynomial normalization.
    @lru_cache(None)
    def f(w):
        if not w:
            return 1
        if w[-1] == "1":
            return p * f(w[:-1])
        i = w.rfind("1")
        if i < 0:
            return q * f(w[:-1])
        return p * q * (f(w[:-1]) + f(w[:i] + w[i+1:]))

    count = 0
    for n in range(depth + 1):
        for k in range(1 << n):
            w = format(k, f"0{n}b") if n else ""
            case = (p, q, w)
            require(reduce_left(w), weights[k], case)
            require(f(w), p**w.count("1") * q**w.count("0") * weights[k], case)
            count += 1
    r = p + q
    require(sum(weights[:8]), 4 + 3*r + r*r, (p, q, 3))
    require(sum(weights[:16]), r**3 + 4*r**2 + 6*r + 5 + p*q*(r-1), (p, q, 4))
    return count, weights[6]


if __name__ == "__main__":
    total = 0
    for p, q in product(range(-3, 5), repeat=2):
        count, six = check(p, q, 10)
        total += count
        if (p, q) in [(2, 1), (1, 2)]:
            print(f"110 at p={p}, q={q} has weight {six}")
    print(f"PASS {total} word/parameter cases, lengths 0..10, grid [-3,4]^2.")
    print("Checked leftmost reductions, polynomial normalization, and rows 3 and 4.")
