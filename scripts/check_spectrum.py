"""Recount pair and triple sums directly for the witnesses through size 24."""

from itertools import combinations
from math import comb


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


def main():
    for n in (3, 4):
        assert len(restricted_sums(tuple(range(n)), 3)) == 3 * n - 8 == comb(n, 3)

    path = check_path(5, [
        ((0, 1, 2, 3, 4), (7, 7)),
        ((0, 1, 2, 3, 5), (8, 8)),
        ((0, 1, 2, 3, 6), (9, 9)),
        ((0, 1, 2, 4, 8), (10, 10)),
    ])
    for n in range(5, 24):
        path = check_path(n + 1, extend(n, path))

    print("Direct enumeration checked every target cardinality for 3 <= k <= 24.")


if __name__ == "__main__":
    main()
