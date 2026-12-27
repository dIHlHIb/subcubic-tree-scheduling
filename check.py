"""Self-contained certificate for the subcubic-tree threshold. Python 3.9+."""
from fractions import Fraction
from itertools import combinations_with_replacement, product

# Vertex 0 is the shared terminal. Edges are (endpoint, endpoint, period).
BRANCH = ((0,4,4), (4,5,12), (4,3,2), (3,1,3), (1,2,6),
          (1,6,3), (6,7,2), (7,8,4), (7,9,12))


def density():
    edges = []
    for offset in (0, 9, 18):
        for a, b, p in BRANCH:
            edges.append((a + offset if a else 0, b + offset, p))
    # Root the actual graph. Greedily give each edge 12/p distinct
    # colors from ten, none shared at a vertex. Each color has weight 1/12.
    vertices = {0}
    pending = list(edges)
    used = [set() for _ in range(28)]
    while pending:
        a, b, p = next(e for e in pending if (e[0] in vertices) != (e[1] in vertices))
        pending.remove((a,b,p))
        vertices.update([a,b])
        available = sorted(set(range(10)) - used[a] - used[b])
        assert 12 % p == 0 and len(available) >= 12//p
        for color in available[:12//p]:
            used[a].add(color)
            used[b].add(color)
    assert len(vertices) == 28 and len(edges) == 27
    assert max(sum(v in e[:2] for e in edges) for v in vertices) == 3
    loads = [sum(Fraction(1,p) for a,b,p in edges if v in (a,b)) for v in vertices]
    assert max(loads) == Fraction(5,6)
    print(len(vertices), "vertices,", len(edges), "edges, poly density", max(loads))


def possible_outlets():
    # Direct finite-horizon search on a single branch. Keep the first edge's
    # exact history. Adding any compatible private edge never hurts.
    ends = [set(e[:2]) for e in BRANCH]
    days = []
    for bits in product((0,1), repeat=len(ends)):
        occupied = set().union(*(s for s,b in zip(ends,bits) if b))
        if len(occupied) != 2*sum(bits):
            continue
        if all(occupied & pair for pair in ends[1:]):
            days.append(bits)
    periods = tuple(p for a,b,p in BRANCH)
    states = {((0,)*len(ends), 0)}
    for day in range(36):
        after = set()
        for ages, mask in states:
            for bits in days:
                nxt = tuple(0 if b else t+1 for t,b in zip(ages,bits))
                if all(a < p for a,p in zip(nxt,periods)):
                    after.add((nxt, mask | ((bits[0] << (day-12)) if 12 <= day < 24 else 0)))
        states = after
    return {mask for ages,mask in states}

# Classes 8 and 13 stand for 8..12 and >=13. Representatives modulo shift.
PALETTE = {
    2: [(0,1,3,4,6,8,10), (0,2,4,6,8,10)],
    3: [(0,3,6,9), (0,2,5,6,9)],
    4: [(0,3,6,8), (0,2,5,8), (0,4,8)],
    5: [(0,3,7), (0,2,7), (0,4,8)],
    6: [(0,6), (0,2,7)],
    7: [(0,6), (0,5)],
    8: [(0,6), (0,4)],
    13: [(0,)]
}


def rotations(days):
    return {sum(1 << ((x+t) % 12) for x in days) for t in range(12)}


def extension():
    lower = {p: Fraction(1,p) for p in PALETTE}
    lower.update({8: Fraction(1,12), 13: Fraction(0)})
    choices = {}
    for p, patterns in PALETTE.items():
        choices[p] = set()
        for days in patterns:
            assert list(days) == sorted(set(days)) and days[0] == 0 and days[-1] < 12
            assert max(b-a for a,b in zip(days,days[1:]+(12,))) <= p
            choices[p].update(rotations(days))
    tests = 0
    for a,b,c in product(PALETTE, repeat=3):
        if lower[a]+lower[b]+lower[c] >= Fraction(5,6):
            continue
        # Test ordered children and every phase of the prescribed parent.
        for x in choices[a]:
            assert any(not (x&y or x&z or y&z) for y in choices[b] for z in choices[c]), (a,b,c,x)
            tests += 1
    print(sum(map(len,PALETTE.values())), "representatives,", tests, "ordered extension checks")


def main():
    if not __debug__:
        raise RuntimeError("Use Python without -O to enable the checks.")
    density()
    masks = possible_outlets()
    assert masks == rotations((2,5,7,10))
    assert not any(not (a&b or a&c or b&c)
                   for a,b,c in combinations_with_replacement(masks,3))
    print("36 days,", len(masks), "central outlet patterns, no compatible triple")
    extension()


if __name__ == "__main__":
    main()
