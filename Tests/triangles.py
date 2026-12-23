"""Exhaustive independent check, with labelled vertices and named colours."""
from collections import Counter
from itertools import combinations, permutations
from math import comb


def verify(n, expected, witness):
    edges = list(combinations(range(n), 2))
    triples = [tuple(edges.index(e) for e in combinations(t, 2))
               for t in combinations(range(n), 3)]
    # Build directed lookups independently of the combinations of each triple.
    index = {(x, y): i for i, (x, y) in enumerate(edges)}
    index.update({(y, x): i for i, (x, y) in enumerate(edges)})
    ordered = [(index[x, y], index[y, z], index[z, x])
               for x, y, z in permutations(range(n), 3)]
    incident = [sum(1 << i for i, e in enumerate(edges) if v in e)
                for v in range(n)]
    histogram = Counter()
    for mask in range(1 << len(edges)):
        red = [(mask >> i) & 1 for i in range(len(edges))]
        mono = sum(red[i] == red[j] == red[k] for i, j, k in triples)
        ordered_mono = sum(red[i] == red[j] == red[k] for i, j, k in ordered)
        if ordered_mono != 6 * mono:
            raise ValueError(("six orders", n, mask, ordered_mono, mono))
        degrees = [(mask & star).bit_count() for star in incident]
        if n == 5 and (mono == 0) != all(d == 2 for d in degrees):
            raise ValueError(("K5 equality", mask, mono, degrees))
        if n == 6 and (mono == 2) != all(d in (2, 3) for d in degrees):
            raise ValueError(("K6 equality", mask, mono, degrees))
        wedges = sum(d * (n - 1 - d) for d in degrees)
        if 2 * mono + wedges != 2 * comb(n, 3):
            raise ValueError((n, mask, mono, degrees))
        capacity = n * ((n - 1) ** 2 // 4)
        if 6 * comb(n, 3) > 6 * mono + 3 * capacity:
            raise ValueError(("Goodman bound", n, mask, mono))
        histogram[mono] += 1
    minimum = min(histogram)
    attained = sum(len({witness(*e) for e in combinations(t, 2)}) == 1
                   for t in combinations(range(n), 3))
    result = sum(histogram.values()), minimum, histogram[minimum]
    if result != expected or attained != minimum:
        raise ValueError((n, result, attained))
    print(f"K{n}: {result[0]} colourings, {result[2]} attain {minimum}")


if __name__ == "__main__":
    for n, minima in enumerate([1, 1, 2, 6, 18]):
        verify(n, (2 ** comb(n, 2), 0, minima), lambda i, j: i // 2 == j // 2)
    verify(5, (1024, 0, 12), lambda i, j: j - i in (1, 4))
    verify(6, (32768, 2, 1760), lambda i, j: i // 3 == j // 3)
