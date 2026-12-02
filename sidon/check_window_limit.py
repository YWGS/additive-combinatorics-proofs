"""Exact check of the five limits in window_limit.md. Standard library only."""

from fractions import Fraction


CASES = ((13, 227), (14, 261), (15, 297), (17, 375), (20, 509))
CUTOFF = 376


def remainder_bonus(mass, colors):
    residue = mass % colors
    return residue * (colors - residue)


def gap_from_coloring_bound(weights, colors, points):
    """Evaluate both sides directly from shift overlaps and individual site masses."""
    width = len(weights)
    upper = colors * sum(
        wi * wj * (points if i == j else colors)
        for i, wi in enumerate(weights) for j, wj in enumerate(weights)
    )
    lower = sum(
        wi * wj * (points - abs(i - j))
        for i, wi in enumerate(weights) for j, wj in enumerate(weights)
    )
    for site in range(points + width - 1):
        mass = sum(w for i, w in enumerate(weights) if i <= site < i + points)
        lower += remainder_bonus(mass, colors)
    return lower - upper


def maximum_gap(mass, colors, points):
    """Shortest path through prefix masses, with the width constraint relaxed."""
    A = colors * (points - colors)
    total_bonus = remainder_bonus(mass, colors)
    jump_cost = [A * step * step for step in range(mass + 1)]
    cost = [0] * (mass + 1)
    for v in range(1, mass + 1):
        cost[v] = min(cost[u] + jump_cost[v - u] for u in range(v))
        if v < mass:
            cost[v] += (
                2 * v * (mass - v)
                - remainder_bonus(v, colors)
                - remainder_bonus(mass - v, colors)
                + total_bonus
            )
    target = (points - colors**2) * mass**2 + points * total_bonus
    return target - cost[mass]


def compositions(mass):
    if mass == 0:
        yield ()
    else:
        for first in range(1, mass + 1):
            for tail in compositions(mass - first):
                yield (first,) + tail


def check_small_examples(colors, points):
    for mass in range(1, 8):
        best = max(gap_from_coloring_bound(w, colors, points) for w in compositions(mass))
        assert best == maximum_gap(mass, colors, points)
    # The test includes leading/trailing zero weights and an internal zero.
    for w in ((0, 1, 2), (1, 0, 2), (1, 2, 0), (3, 0, 1, 0, 2)):
        packed = tuple(value for value in w if value)
        assert gap_from_coloring_bound(w, colors, points) <= gap_from_coloring_bound(
            packed, colors, points
        )


def check_large_masses(colors, points):
    # Machin's identity and the alternating arctangent series certify pi > p.
    fifth = Fraction(1, 5)
    atan_fifth_lower = sum(
        (-1)**j * fifth**(2*j + 1) / (2*j + 1) for j in range(4)
    )
    p = Fraction(314159, 100000)
    assert 16 * atan_fifth_lower - Fraction(4, 239) > p
    A = colors * (points - colors)
    threshold = points - colors**2 + Fraction(points * colors**2, 2 * CUTOFF**2)
    assert threshold > 0
    squared_margin = (A - Fraction(1, 3)) * p**2 / 8 - threshold**2
    assert squared_margin > 0
    return squared_margin


def main():
    for colors, points in CASES:
        check_small_examples(colors, points)
        gap, mass = max(
            (maximum_gap(s, colors, points), -s) for s in range(1, CUTOFF)
        )
        assert gap <= 0
        margin = check_large_masses(colors, points)
        print(
            f"k={colors}, n={points}: max gap for S=1..{CUTOFF-1} is {gap} "
            f"(attained at S={-mass}); squared large-mass margin = {margin}"
        )


if __name__ == "__main__":
    main()
