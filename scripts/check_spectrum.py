"""Check the triple-sum construction and four finite higher-fold spectra."""

from itertools import combinations
from math import comb
from pathlib import Path


def restricted_sums(points, size):
    return {sum(group) for group in combinations(points, size)}


def counts(points):
    return tuple(len(restricted_sums(points, size)) for size in (2, 3))


def check_path(n, candidates):
    path = []
    seen = set()
    for points, expected in candidates:
        assert len(set(points)) == n, points
        profile = counts(points)
        assert profile == expected, (n, points, profile, expected)
        if path:
            previous, _ = path[-1]
            assert all(y - x in (0, 1) for x, y in zip(previous, profile)), (n, previous, profile)
            if profile == previous:
                continue
        path.append((profile, points))
        seen.add(profile[1])

    assert path[0][0] == (2 * n - 3, 3 * n - 8)
    assert path[-1][0] == (comb(n, 2), comb(n, 3))
    assert seen == set(range(3 * n - 8, comb(n, 3) + 1))
    return path


def extend(n, path):
    interval = tuple(range(n))
    for u in range(n, 3 * n - 5):
        profile = (
            2 * n - 3 + min(n, u + 2 - n),
            3 * n - 8 + min(2 * n - 3, u + 3 - n),
        )
        yield interval + (u,), profile

    for index, ((pairs, triples), points) in enumerate(path):
        t = max(restricted_sums(points, 3)) - min(restricted_sums(points, 2))
        assert t > max(points), (n, points, t)
        # The connector already ends at the higher lift of the first profile.
        if index > 0:
            yield points + (t,), (pairs + n, pairs + triples - 1)
        yield points + (t + 1,), (pairs + n, pairs + triples)


def check_small_spectra():
    cases = {(4, 8), (4, 9), (4, 10), (5, 10)}
    seen = {case: set() for case in cases}
    witness_file = Path(__file__).with_name("small_restricted_sumset_witnesses.txt")
    for line in witness_file.read_text(encoding="utf-8").splitlines():
        if line.startswith("#"):
            continue
        h, k, size, *points = map(int, line.split())
        assert len(points) == len(set(points)) == k, line
        # Update in descending order so each sum uses the new point at most once.
        sums_by_length = [{0}] + [set() for _ in range(h)]
        for point in points:
            for j in range(h, 0, -1):
                sums_by_length[j].update(s + point for s in sums_by_length[j - 1])
        assert len(sums_by_length[h]) == size, line
        assert size not in seen[h, k], line
        seen[h, k].add(size)

    for (h, k), sizes in sorted(seen.items()):
        lo, hi = h * (k - h) + 1, comb(k, h)
        assert sizes == set(range(lo, hi + 1)), (h, k)
        print(f"Checked h={h}, k={k}: every cardinality in [{lo}, {hi}].")


def main():
    for n in (3, 4):
        assert len(restricted_sums(tuple(range(n)), 3)) == 3 * n - 8 == comb(n, 3)

    path = check_path(5, [
        ((0, 1, 2, 3, 4), (7, 7)),
        ((0, 1, 2, 3, 5), (8, 8)),
        ((0, 1, 2, 3, 6), (9, 9)),
        ((0, 1, 2, 4, 8), (10, 10)),
    ])
    previous_maxima = [2, 4, 8]
    for n in range(5, 24):
        path = check_path(n + 1, extend(n, path))
        largest_element = max(max(points) for _, points in path)
        assert largest_element == sum(previous_maxima), (n + 1, largest_element)
        if n + 1 == 15:
            assert largest_element == 3410
        previous_maxima = previous_maxima[1:] + [largest_element]

    print("Direct enumeration checked every triple-sum cardinality for 3 <= k <= 24.")
    check_small_spectra()


if __name__ == "__main__":
    main()
