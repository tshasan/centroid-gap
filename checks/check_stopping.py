#!/usr/bin/env python3
"""Exact witnesses for the four per-query stopping theorems.

Thm A: safe stopping bounds (L2 ball, inner-product ball, Voronoi bisector).
Thm B: adversarial realizability for ball+mean and Voronoi+mean.
Thm C: fixed nprobe against a per-query budget oracle.
Thm D: the price of certainty with Voronoi+mean+radius and adaptive order.

Every quantitative assertion is in ``fractions.Fraction`` arithmetic.  Square
roots are never evaluated: a comparison ``sqrt(A) <= B`` is checked as
``A <= B * B`` after both sides are known to be nonnegative.
"""

from fractions import Fraction
from time import perf_counter


# Exact rational vectors and elementary checks


def add(first, second):
    return tuple(a + b for a, b in zip(first, second))


def sub(first, second):
    return tuple(a - b for a, b in zip(first, second))


def scale(vector, factor):
    return tuple(factor * value for value in vector)


def dot(first, second):
    return sum((a * b for a, b in zip(first, second)), Fraction(0))


def norm_squared(vector):
    return dot(vector, vector)


def zero(dimension):
    return tuple(Fraction(0) for _ in range(dimension))


def axis(dimension, index, value=Fraction(1)):
    return tuple(value if j == index else Fraction(0) for j in range(dimension))


def mean(points):
    return tuple(Fraction(sum(axis_values), len(points)) for axis_values in zip(*points))


def ceil_fraction(value):
    return -((-value.numerator) // value.denominator)


def unique_minimum(values):
    best = min(values)
    assert values.count(best) == 1
    return best


# Sparse rational vectors: a point is a dict from coordinate index to Fraction.
# Thm D has only one or two nonzero coordinates per point, so sparse arithmetic
# keeps the exact checks fast even at k = 32.


def sparse_axis(dimension, index, value=Fraction(1)):
    del dimension  # the index is all that a sparse point needs
    return {index: value} if value else {}


def sparse_add(first, second):
    result = dict(first)
    for index, value in second.items():
        updated = result.get(index, Fraction(0)) + value
        if updated:
            result[index] = updated
        else:
            result.pop(index, None)
    return result


def sparse_sub(first, second):
    return sparse_add(first, {index: -value for index, value in second.items()})


def sparse_norm_squared(vector):
    return sum((value * value for value in vector.values()), Fraction(0))


def sparse_distance_squared(first, second):
    return sparse_norm_squared(sparse_sub(first, second))


def sparse_mean(points):
    totals = {}
    for point in points:
        for index, value in point.items():
            totals[index] = totals.get(index, Fraction(0)) + value
    count = len(points)
    return {index: value / count for index, value in totals.items() if value}


def sparse_key(point):
    return frozenset(point.items())


def check_l2_ball(query, center, point, radius):
    """Check ``||point-center|| <= radius => ||query-center|| - radius <= ||query-point||``.

    Let a = ||query-center||, b = ||query-point|| and r = radius.  Both sides
    are nonnegative, so a <= b + r is equivalent to a^2 <= (b+r)^2.  After
    moving b^2 and r^2 to the left, only a rational square has to be checked.
    """
    assert radius >= 0
    point_center_squared = norm_squared(sub(point, center))
    assert point_center_squared <= radius * radius
    query_center_squared = norm_squared(sub(query, center))
    query_point_squared = norm_squared(sub(query, point))
    assert query_center_squared >= 0 and query_point_squared >= 0
    excess = query_center_squared - query_point_squared - radius * radius
    if excess > 0:
        assert excess * excess <= 4 * query_point_squared * radius * radius
    return query_center_squared, query_point_squared


def check_ip_ball(query, center, point, radius):
    """Check ``||point-center|| <= radius => <query,point> <= <query,center> + ||query|| radius``.

    The difference is ``s = <query, point-center>``.  If s <= 0 the claim is
    immediate.  Otherwise Cauchy-Schwarz plus the ball hypothesis gives
    ``s^2 <= ||query||^2 ||point-center||^2 <= ||query||^2 radius^2``.
    """
    assert radius >= 0
    point_center_squared = norm_squared(sub(point, center))
    assert point_center_squared <= radius * radius
    query_squared = norm_squared(query)
    difference = dot(query, sub(point, center))
    if difference > 0:
        # Cauchy-Schwarz, then the radius hypothesis.
        assert difference * difference <= query_squared * point_center_squared
        assert difference * difference <= query_squared * radius * radius
    assert dot(query, point) - dot(query, center) == difference
    return difference


def check_voronoi_bisector(query, first_center, second_center, point):
    """Check the bisector bound used by exact Voronoi stopping.

    Hypothesis: ``||point-second|| <= ||point-first||``, so the point is in
    the Voronoi cell of the second center.  Let ``d = second-first`` and
    ``D = ||second||^2 - ||first||^2``.  Expanding the hypothesis gives
    ``2 <point,d> >= D``.  The left side of the conclusion is
    ``-2 <query,d> + D``, hence at most ``2 <point-query,d>``.  The final
    squared check is Cauchy-Schwarz for that last inner product.
    """
    delta = sub(second_center, first_center)
    difference_of_norms = norm_squared(second_center) - norm_squared(first_center)

    # The hypothesis is ||point-second|| <= ||point-first||, so the point is
    # in the Voronoi cell of the second center.
    assert norm_squared(sub(point, second_center)) <= norm_squared(sub(point, first_center))
    assert 2 * dot(point, delta) >= difference_of_norms

    left = norm_squared(sub(query, second_center)) - norm_squared(sub(query, first_center))
    shifted = dot(sub(point, query), delta)
    assert left <= 2 * shifted
    if shifted > 0:
        assert shifted * shifted <= norm_squared(sub(query, point)) * norm_squared(delta)

    # Direct certificate of ``left <= 2 ||query-point|| ||delta||``.
    if left > 0:
        assert left * left <= 4 * norm_squared(sub(query, point)) * norm_squared(delta)
    return left


def check_spherical_cap_counterexample():
    """A rational unit-sphere example where the naive IP ball bound overshoots.

    The cap is the set of unit ``x`` with ``||x-c|| <= rho``.  The point
    ``xstar`` is certified optimal by the normal-cone certificate
    ``q = lambda xstar + mu (xstar-c)`` with ``lambda, mu > 0``: both unit-ball
    and cap constraints are active and the two outward normals are independent,
    so this is the normal cone of the intersection of the two balls at xstar.
    The naive IP ball bound is still a sound upper bound, but it is not tight:
    a stopping rule that treats it as the cap maximum is not instance-optimal.
    """
    query = (Fraction(1), Fraction(0))
    xstar = (Fraction(6887, 7225), Fraction(2184, 7225))
    center = (Fraction(4633, 7225), Fraction(5544, 7225))
    radius = Fraction(14, 25)

    assert norm_squared(query) == 1
    assert norm_squared(xstar) == 1
    assert norm_squared(center) == 1
    assert norm_squared(sub(xstar, center)) == radius * radius

    lam = Fraction(250, 289)
    mu = Fraction(325, 578)
    assert lam > 0 and mu > 0
    assert add(scale(xstar, lam), scale(sub(xstar, center), mu)) == query
    normal_determinant = (
        xstar[0] * (xstar[1] - center[1])
        - xstar[1] * (xstar[0] - center[0])
    )
    assert normal_determinant != 0

    true_maximum = dot(query, xstar)
    naive_bound = dot(query, center) + radius  # ||query|| = 1
    assert true_maximum == Fraction(6887, 7225)
    assert true_maximum < 1
    assert naive_bound == Fraction(8679, 7225)
    assert naive_bound > 1
    assert naive_bound > true_maximum
    return true_maximum, naive_bound, radius


# Thm B: adversarial realizability for ball+mean and Voronoi+mean


def ball_and_voronoi_mean_witness(centroids, target, radius, target_point, count):
    """Return ``count`` distinct rational points with the required constraints.

    The first point is ``target_point``.  With ``d = target_point - c_target``
    and ``m = count``, the other points are

        c_target - d/(m-1) + eps * a_r * u,

    where the rational coefficients ``a_r`` are nonzero, distinct and sum to
    zero, and ``u`` is a rational unit direction.  The mean is therefore exactly
    ``c_target``.  A sufficiently small ``eps`` keeps every point in the target
    ball and, because ``radius/(m-1) < r_in``, strictly inside the target
    Voronoi cell.
    """
    assert count >= 3
    assert radius >= 0
    assert len(centroids) >= 2
    dimension = len(centroids[0])
    center = centroids[target]
    # r_in = (1/2) min_{i != target} ||c_i - c_target||, squared.
    squared_inradius = min(
        norm_squared(sub(other, center))
        for index, other in enumerate(centroids)
        if index != target
    ) / 4
    assert squared_inradius > 0

    displacement = sub(target_point, center)
    assert norm_squared(displacement) <= radius * radius
    assert all(
        norm_squared(sub(target_point, center)) < norm_squared(sub(target_point, other))
        for index, other in enumerate(centroids)
        if index != target
    )

    # Hypothesis radius/(m-1) < r_in, written without square roots.
    assert (
        radius * radius < (count - 1) ** 2 * squared_inradius
    ), "radius/(m-1) < r_in is required"

    terms = count - 1
    coefficients = [Fraction(r) for r in range(1, terms)]
    coefficients.append(-Fraction(terms * (terms - 1), 2))
    assert len(set(coefficients)) == terms
    assert 0 not in coefficients
    assert sum(coefficients) == 0

    direction = axis(dimension, 0)
    base = scale(displacement, -Fraction(1, terms))

    def build(step):
        return [target_point] + [
            add(center, add(base, scale(direction, step * coefficient)))
            for coefficient in coefficients
        ]

    step = Fraction(1, 1000)
    for _ in range(400):
        points = build(step)
        if len(set(points)) != count:
            step /= 2
            continue
        if not all(norm_squared(sub(point, center)) <= radius * radius for point in points):
            step /= 2
            continue
        if not all(
            norm_squared(sub(point, center)) < norm_squared(sub(point, other))
            for point in points
            for index, other in enumerate(centroids)
            if index != target
        ):
            step /= 2
            continue
        break
    else:
        raise AssertionError("could not choose a small enough rational step")

    assert len(set(points)) == count
    assert points[0] == target_point
    assert mean(points) == center
    assert all(norm_squared(sub(point, center)) <= radius * radius for point in points)
    assert all(
        norm_squared(sub(point, center)) < norm_squared(sub(point, other))
        for point in points
        for index, other in enumerate(centroids)
        if index != target
    )
    return points


def check_ball_mean_theorem():
    checked = 0
    for centroid_count in (2, 3, 5, 8):
        dimension = max(centroid_count, 1)
        centroids = [zero(dimension)]
        for index in range(1, centroid_count):
            centroids.append(scale(axis(dimension, 0), Fraction(10 * index)))
        inradius = Fraction(5)  # half the spacing between adjacent centroids
        for count in (3, 4, 5, 7):
            radius = Fraction(count - 1) * inradius / 4
            assert radius / (count - 1) < inradius
            for target in range(centroid_count):
                for offset in (Fraction(0), radius / 2, -radius / 3, 9 * radius / 10):
                    target_point = add(centroids[target], scale(axis(dimension, 0), offset))
                    if not all(
                        norm_squared(sub(target_point, centroids[target]))
                        < norm_squared(sub(target_point, other))
                        for index, other in enumerate(centroids)
                        if index != target
                    ):
                        continue
                    ball_and_voronoi_mean_witness(
                        centroids, target, radius, target_point, count
                    )
                    checked += 1
    return checked


# Thm C: fixed nprobe versus a per-query budget oracle


def check_ranked_workload(k):
    """Check that the exact rational router scores give the expected ranks.

    The scores use the SphericalIVF replay parameter ``t = 1/(1000 k^2)``.
    """
    parameter = Fraction(1, 1000 * k * k)
    easy_scores = [Fraction(index) * parameter for index in range(k)]
    hard_scores = [Fraction(k - 1 - index) * parameter for index in range(k)]
    assert len(set(easy_scores)) == k
    assert len(set(hard_scores)) == k
    easy_rank = 1 + sum(score < easy_scores[0] for score in easy_scores)
    hard_rank = 1 + sum(score < hard_scores[0] for score in hard_scores)
    assert easy_rank == 1
    assert hard_rank == k
    return parameter, easy_rank, hard_rank


def check_balanced_workload(k, target, workload_scale):
    """A balanced workload of ``k`` lists, each of size ``k``.

    There are ``a`` easy queries whose winner is in the rank-1 list and ``b``
    hard queries whose winner is in the rank-k list.  The counts are chosen so
    that ``a/Q < target`` by exactly one query: a fixed budget ``p < k`` misses
    that query and cannot reach the target, while a budget ``p = k`` can.  The
    budget oracle scans one list for every easy query, all ``k`` lists for that
    single hard query, and one list for the remaining hard queries.
    """
    total = 1000 * workload_scale
    easy = ceil_fraction(target * total) - 1
    hard = total - easy
    assert easy >= 0 and hard > 0
    assert Fraction(easy, total) < target
    assert ceil_fraction(target * total - easy) == 1
    assert easy + 1 >= target * total

    parameter, easy_rank, hard_rank = check_ranked_workload(k)
    assert parameter == Fraction(1, 1000 * k * k)

    # Fixed nprobe: p < k misses every hard winner, so its recall is easy/Q.
    for probes in range(1, k):
        recall = Fraction(easy, total)
        assert recall < target
    # p = k retrieves every winner.
    assert Fraction(easy + hard, total) >= target
    assert easy_rank == 1 and hard_rank == k

    list_sizes = (k,) * k  # balanced: k lists, each of size k
    assert len(list_sizes) == k and sum(list_sizes) == k * k
    fixed_per_query = k + sum(list_sizes)  # k routing scores + every point
    fixed_total = total * fixed_per_query

    oracle_easy = k + k  # one list of size k
    oracle_hard_full = k + k * k
    oracle_total = easy * oracle_easy + oracle_hard_full + (hard - 1) * oracle_easy
    assert oracle_total == total * 2 * k + k * (k - 1)

    ratio = Fraction(fixed_total, oracle_total)
    assert ratio == Fraction(total * (k + 1), 2 * total + k - 1)
    limit = Fraction(k + 1, 2)
    assert ratio < limit  # finite workloads approach the limit from below
    assert limit - ratio == Fraction(k * k - 1, 2 * (2 * total + k - 1))
    return ratio, limit, parameter


def check_unbalanced_workload(size):
    """Two lists of sizes ``1`` and ``N-1``.

    A rule that must scan both lists does ``2 + N`` work.  The oracle scans the
    singleton list for an easy query, doing ``2 + 1 = 3`` work.  The exact ratio
    is ``(N+2)/3``; its leading term as ``N`` grows is ``N/3``.
    """
    assert size >= 2
    list_sizes = (1, size - 1)
    assert sum(list_sizes) == size
    fixed_work = 2 + size  # route to both lists and scan all N points
    oracle_work = 2 + 1  # route and scan only the singleton list
    ratio = Fraction(fixed_work, oracle_work)
    assert ratio == Fraction(size + 2, 3)
    assert ratio - Fraction(size, 3) == Fraction(2, 3)
    return ratio


# Thm D: Voronoi + mean + radius + arbitrary adaptive order


def build_zero_list(k):
    """``k`` distinct rational points on the ``e_0`` axis with exact mean zero.

    Every point is in the open Voronoi cell of ``c_0 = 0``.  The closest point
    is at distance ``111/100``, and it is unique.
    """
    positive_count = k // 2 + k % 2
    negative_count = k - positive_count
    positives = [Fraction(111, 100) + Fraction(index, 1000) for index in range(positive_count)]
    positive_sum = sum(positives)
    average_negative = positive_sum / negative_count
    if negative_count == 1:
        step = Fraction(1, 100000)
    else:
        step = min(
            (average_negative - Fraction(111, 100)) / (2 * (negative_count - 1)),
            Fraction(1, 100000),
        )
    negatives = [
        average_negative + step * (Fraction(index) - Fraction(negative_count - 1, 2))
        for index in range(negative_count)
    ]
    assert sum(negatives) == positive_sum
    values = positives + [-value for value in negatives]
    assert len(set(values)) == k
    assert sum(values) == 0
    assert min(abs(value) for value in values) == Fraction(111, 100)
    assert sum(abs(value) == Fraction(111, 100) for value in values) == 1
    return [sparse_axis(k, 0, value) for value in values]


def build_positive_list(k, target):
    """``k`` distinct rational points with exact mean ``2 e_target``.

    The first point is at distance exactly ``101/100`` from the centroid and
    every other point is closer.  All points are strictly in the target Voronoi
    cell and at distance at least ``299/200`` from the origin.
    """
    perpendicular = 2 if target == 1 else 1
    first = sparse_axis(k, target, Fraction(2) + Fraction(101, 100))
    offset = -Fraction(101, 100 * (k - 1))
    count = k - 1
    coefficients = [Fraction(index) - Fraction(count - 1, 2) for index in range(count)]
    assert len(set(coefficients)) == count
    assert sum(coefficients) == 0

    largest = max(abs(value) for value in coefficients)
    slack = Fraction(101, 100) ** 2 - offset * offset
    step = Fraction(1, 100)
    while step * step * largest * largest > slack / 2:
        step /= 2
    points = [first] + [
        sparse_add(
            sparse_axis(k, target, Fraction(2) + offset),
            sparse_axis(k, perpendicular, step * coefficient),
        )
        for coefficient in coefficients
    ]
    return points


def build_adversarial_list(k, target):
    """Replace list ``target`` and insert ``(101/100) e_target``.

    The replacement keeps the exact mean ``2 e_target`` and the *attained*
    radius ``101/100`` (the point ``(301/100) e_target`` stays), stays in the
    target Voronoi cell, and contains a point that beats every point of list
    zero.  This is the construction of ``Stopping.price_of_certainty_exact``:
    ``1.01 e``, ``3.01 e`` and ``k - 2`` balancing points ``(2 - 0.02/(k-2)) e``
    separated along a perpendicular axis by coefficients that sum to zero.
    """
    perpendicular = 2 if target == 1 else 1
    intruder = sparse_axis(k, target, Fraction(101, 100))
    keeper = sparse_axis(k, target, Fraction(301, 100))
    offset = -Fraction(2, 100 * (k - 2))
    count = k - 2
    coefficients = [Fraction(index) - Fraction(count - 1, 2) for index in range(count)]
    assert len(set(coefficients)) == count
    assert sum(coefficients) == 0

    largest = max(abs(value) for value in coefficients)
    slack = Fraction(101, 100) ** 2 - offset * offset
    step = Fraction(1, 100)
    while step * step * largest * largest > slack / 2:
        step /= 2
    points = [intruder, keeper] + [
        sparse_add(
            sparse_axis(k, target, Fraction(2) + offset),
            sparse_axis(k, perpendicular, step * coefficient),
        )
        for coefficient in coefficients
    ]
    return points


def check_price_of_certainty(k):
    centroids = [{}] + [{index: Fraction(2)} for index in range(1, k)]
    radius = Fraction(101, 100)

    lists = [build_zero_list(k)] + [build_positive_list(k, index) for index in range(1, k)]
    points = [point for row in lists for point in row]
    assert len(points) == k * k
    assert all(0 <= index < k for point in points for index in point)
    assert len({sparse_key(point) for point in points}) == k * k

    for target, row in enumerate(lists):
        assert sparse_mean(row) == centroids[target]
        assert all(
            sparse_distance_squared(point, centroids[target])
            < sparse_distance_squared(point, other)
            for point in row
            for index, other in enumerate(centroids)
            if index != target
        )

    # List zero: exact minimum in the required interval and a unique winner.
    zero_distances = [sparse_norm_squared(point) for point in lists[0]]
    assert min(zero_distances) == Fraction(111, 100) ** 2
    assert unique_minimum(zero_distances) == Fraction(111, 100) ** 2

    # Positive lists: exact radius maximum and distance from the query.
    for target in range(1, k):
        distances = [
            sparse_distance_squared(point, centroids[target]) for point in lists[target]
        ]
        assert max(distances) == radius * radius
        assert all(
            sparse_norm_squared(point) >= Fraction(299, 200) ** 2
            for point in lists[target]
        )

    # The true unique nearest neighbor is in list zero.
    all_distances = [sparse_norm_squared(point) for row in lists for point in row]
    closest = unique_minimum(all_distances)
    nearest_index = all_distances.index(closest)
    assert nearest_index < k  # list zero occupies the first block
    assert closest == Fraction(111, 100) ** 2
    oracle_work = k + k  # k routing scores plus one list of size k

    # Every other list can be replaced so that it contains a closer point.
    for target in range(1, k):
        replacement = build_adversarial_list(k, target)
        assert len({sparse_key(point) for point in replacement}) == k
        assert sparse_mean(replacement) == centroids[target]
        replacement_distances = [
            sparse_distance_squared(point, centroids[target]) for point in replacement
        ]
        # Exact radius: the maximum distance is attained, not only bounded.
        assert max(replacement_distances) == radius * radius
        assert all(
            sparse_distance_squared(point, centroids[target])
            < sparse_distance_squared(point, other)
            for point in replacement
            for index, other in enumerate(centroids)
            if index != target
        )
        intruder = sparse_axis(k, target, radius)
        assert intruder in replacement
        assert sparse_norm_squared(intruder) == radius * radius
        assert sparse_norm_squared(intruder) < unique_minimum(zero_distances)
        assert all(
            sparse_norm_squared(point) >= Fraction(299, 200) ** 2
            for point in replacement
            if point != intruder
        )
        replaced = [
            point
            for index, row in enumerate(lists)
            for point in (replacement if index == target else row)
        ]
        assert all(0 <= index < k for point in replaced for index in point)
        assert len({sparse_key(point) for point in replaced}) == k * k

    fixed_work = k + k * k  # k routing scores plus every list
    ratio = Fraction(fixed_work, oracle_work)
    assert ratio == Fraction(k + 1, 2)
    return ratio


def main():
    if not __debug__:
        raise SystemExit("Run without Python's -O option so the checks execute.")
    started = perf_counter()

    # Thm A
    query = (Fraction(1), Fraction(2), Fraction(0))
    center = (Fraction(0), Fraction(0), Fraction(0))
    point = (Fraction(3, 5), Fraction(4, 5), Fraction(0))
    radius = Fraction(1)
    check_l2_ball(query, center, point, radius)
    check_ip_ball(query, center, point, radius)
    check_voronoi_bisector(
        (Fraction(0), Fraction(2), Fraction(0)),
        (Fraction(0), Fraction(0)),
        (Fraction(2), Fraction(0)),
        (Fraction(3, 2), Fraction(1, 2)),
    )
    true_maximum, naive_bound, cap_radius = check_spherical_cap_counterexample()
    print(
        "Thm A: L2 ball, IP ball and Voronoi bisector bounds verified exactly; "
        f"spherical cap max={true_maximum} < naive IP ball bound={naive_bound} "
        f"(rho={cap_radius}, bound>1)."
    )

    # Thm B
    witnesses = check_ball_mean_theorem()
    print(f"Thm B: {witnesses} exact Voronoi+ball+mean witnesses verified.")

    # Thm C
    targets = (Fraction(9, 10), Fraction(19, 20), Fraction(1))
    for k in (4, 8, 16):
        for target in targets:
            for workload_scale in (1, 10, 1000):
                ratio, limit, parameter = check_balanced_workload(k, target, workload_scale)
        assert parameter == Fraction(1, 1000 * k * k)
        # At a large workload the ratio is within 1/1000 of its limit.
        large_ratio, limit, _ = check_balanced_workload(k, Fraction(9, 10), 10**6)
        assert limit - large_ratio < Fraction(1, 1000)
        print(
            f"Thm C balanced k={k}: N={k * k}, fixed/oracle ratio -> {limit} "
            f"= (1+sqrt(N))/2; t={parameter}; large-work gap={limit - large_ratio}."
        )
    unbalanced = [check_unbalanced_workload(size) for size in (4, 16, 1000, 10**6)]
    assert unbalanced[0] == Fraction(6, 3)
    print(
        "Thm C unbalanced k=2: list sizes (1,N-1), exact ratio (N+2)/3; "
        f"sample ratios {unbalanced}."
    )

    # Thm D
    for k in (3, 4, 8, 16, 32):
        ratio = check_price_of_certainty(k)
        print(
            f"Thm D k={k}: {k * k} distinct rational points; every adversarial "
            f"replacement verified; work ratio={ratio}."
        )

    print(f"Exact stopping checks passed in {perf_counter() - started:.2f}s.")


if __name__ == "__main__":
    main()
