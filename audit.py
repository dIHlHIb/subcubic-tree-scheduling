"""Independent checks by center words, window hitting sets and tree recursion."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product

if not __debug__:
    raise RuntimeError("Run without -O")


def instance():
    # Grow outward from the junction in parent-before-child order.
    for i in range(3):
        a, b, c, d, e, f, g, h, j = range(9*i+1, 9*i+10)
        yield from [(0,d,4), (d,e,12), (d,c,2), (c,a,3), (a,b,6),
                    (a,f,3), (f,g,2), (g,h,4), (g,j,12)]


def density():
    edges = list(instance())
    used = {0: set()}
    for u, v, p in edges:
        assert v not in used and u in used and 12 % p == 0
        colors = set(sorted(set(range(10))-used[u])[:12//p])
        assert len(colors)*p == 12
        used[u].update(colors)
        used[v] = colors.copy()
    assert set(used) == set(range(28)) and len(edges) == 27
    assert max(sum(i in (u,v) for u,v,p in edges) for i in used) == 3
    loads = [sum(Fraction(1,p) for u,v,p in edges if i in (u,v)) for i in used]
    assert max(loads) == Fraction(5,6)


def centers(s=""):
    # Interior days 1..34 only. Saturate center idles with the private 6.
    if len(s) == 34:
        yield s
        return
    for x in "LR.":
        if x != "." and s.endswith(x):  # two days without a 2
            continue
        t = s + x
        if len(t) >= 3 and any(a not in t[-3:] for a in "LR"):
            continue
        if len(t) >= 6 and "." not in t[-6:]:
            continue
        yield from centers(t)


def fits(days, period):
    # Every wholly contained window in days 1..34, including both ends.
    return all(y-x <= period for x,y in zip([0]+days, days+[35]))


@lru_cache(10000)
def fork(free):
    # At a 2-3 vertex every interior day uses one of the two edges.
    # The fork may use only days of its 3. Some can be idle.
    eligible = [d for d in free if fits([e for e in free if e != d],4)]
    if not fits(eligible,12):
        return set()
    answers = set()
    for marked in product([0,1],repeat=len(eligible)):
        twelves = [d for d,m in zip(eligible,marked) if m]
        if not fits(twelves,12):
            continue
        rest = [e for e in free if e not in twelves]
        middle = [e for e in rest if 12 <= e <= 23]
        for idle in product([0,1],repeat=len(middle)):
            omit = [e for e,i in zip(middle,idle) if i]
            # Saturation outside the recorded interval does not change it.
            fours = [e for e in rest if e not in omit]
            if fits(fours,4):
                answers.add(frozenset(e-12 for e in fours if 12 <= e <= 23))
    return answers


def obstruction():
    traces = set()
    seen = viable = 0
    for s in centers():
        seen += 1
        left = fork(tuple(i for i,c in enumerate(s,1) if c=="L"))
        if left and fork(tuple(i for i,c in enumerate(s,1) if c=="R")):
            traces.update(left)
            viable += 1
    # The relaxation bounds the trace set from above. Supply lower witnesses
    # by rotating a complete isolated branch and checking all actual windows.
    branch = list(instance())[:9]
    center = "LRL.RLRLR.LR"
    patterns = []
    for shift in range(12):
        cycle = []
        for t in range(12):
            r = (t-shift)%12
            letter = center[r]
            cycle.append([letter=="L" and r!=0, r==0, letter!="L", letter=="L",
                          letter==".", letter=="R", letter!="R",
                          letter=="R" and r!=6, r==6])
        for i,day in enumerate(cycle):
            ends = [v for (u,w,p),on in zip(branch,day) if on for v in (u,w)]
            assert len(ends)==len(set(ends))
            for k,(_,_,p) in enumerate(branch):
                assert any(cycle[(i+j)%12][k] for j in range(p))
        patterns.append(frozenset(i for i,row in enumerate(cycle) if row[0]))
    assert traces == set(patterns) and len(traces)==12
    assert not any(all(a.isdisjoint(b) for a,b in combinations(triple,2))
                   for triple in combinations_with_replacement(traces,3))
    print(seen, "center words,", viable, "survive,", len(traces), "traces, no triple")


def windows():
    # Each character denotes one residue. Work with sets, no bit encoding.
    reps = {2:"013468a 02468a", 3:"0369 02569", 4:"0368 0258 048",
            5:"037 027 048", 6:"06 027", 7:"06 05", 8:"06 04", 13:"0"}
    cost = dict(zip(reps, [210,140,105,84,70,60,35,0]))
    lists = {}
    for f, rows in reps.items():
        lists[f] = {frozenset((int(c,16)+offset)%12 for c in word)
                    for word in rows.split() for offset in range(12)}
        for days in lists[f]:
            for start in range(12):
                assert days.intersection((start+i)%12 for i in range(f))
    count = 0
    # Precompute all two-child unions, then query each parent.
    for b,c in product(reps,repeat=2):
        unions = {y|z for y in lists[b] for z in lists[c] if not y&z}
        for a in reps:
            if cost[a]+cost[b]+cost[c] < 350:
                for x in lists[a]:
                    assert any(x.isdisjoint(u) for u in unions)
                    count += 1
    assert count == 7501
    print(count, "ordered extensions")


def small_trees():
    # Every subcubic shape on 2..5 vertices. All meaningful periods in this
    # sample, and all inclusion-minimal cyclic masks, independent of the table.
    shapes = [(0,), (0,1), (0,1,2), (0,0,0), (0,1,2,3), (0,0,0,3)]
    periods = [2,3,4,5,6,7,8,12,13]
    choices = {}
    for p in periods:
        choices[p] = []
        for size in range(1,13):
            for x in combinations(range(12),size):
                if max(b-a for a,b in zip(x,x[1:]+(x[0]+12,))) <= p:
                    bits = sum(1<<i for i in x)
                    if all(y&bits != y for y in choices[p]):
                        choices[p].append(bits)

    tested = 0
    for parents in shapes:
        for fs in product(periods,repeat=len(parents)):
            loads = [0]*(len(parents)+1)
            for i,(v,p) in enumerate(zip(parents,fs),1):
                loads[v] += 10920//p
                loads[i] += 10920//p
            if max(loads) >= 9100:
                continue

            def search(i,used):
                if i==len(fs):
                    return True
                v = parents[i]
                for x in choices[fs[i]]:
                    if not x&used[v]:
                        nxt = used+[x]
                        nxt[v] |= x
                        if search(i+1,nxt):
                            return True
                return False

            assert search(0,[0])
            tested += 1
    print(tested, "small trees below threshold")


if __name__ == "__main__":
    density()
    obstruction()
    windows()
    small_trees()
