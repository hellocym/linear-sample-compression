"""Exact integer counts for VC-one separation of two prior tests."""
from math import comb


def verify_shell_separation():
    # Zero and the forty one-positive rows. Any nine-point restriction
    # has at most one positive, so the all-zero prior passes that shell.
    n, bits = 40, 4
    shell = 11 * bits // 5 + 1
    if shell != 9 or 8 * (shell - 1) < 7 * shell:
        raise ValueError("the all-zero prior fails the shell test")

    # Uniform weight on seven distinct examples forces exact prediction.
    # Count every seven-point test with precisely one positive.
    width = 7
    tests = width * comb(n, width)
    # A candidate with k ones must supply the positive from its support
    # and all six negatives from its complement. This includes improper rows.
    capacities = [k * comb(n - k, width - 1) for k in range(n + 1)]
    best = max(capacities)
    maximizers = [k for k, value in enumerate(capacities) if value == best]
    if (tests, best, maximizers) != (130_504_920, 8_115_800, [5]):
        raise ValueError("unexpected capacity table")
    if 2**bits * best >= tests:
        raise ValueError("no strict weighted obstruction")
    print(f"Verified shell separation on {n} points, shell={shell}, "
          f"{2**bits} * {best} < {tests}, maximizing k={maximizers}")


if __name__ == "__main__":
    verify_shell_separation()
