from collections import deque
from functools import lru_cache
from pathlib import Path
import sys


def windows(q):
    return tuple(2 * (age // 4) + 1 for age in range(4 * q))


def compositions(q):
    state = {(0, 0, 0, 0): 0}
    for age, width in enumerate(windows(q)):
        following = {}
        for counts, code in state.items():
            for i in range(4):
                updated = (*counts[:i], counts[i] + width, *counts[i + 1 :])
                following[updated] = code + i * 4**age
        state = following
    return state


def parts(n, k, minimum=1):
    if k == 1:
        if n >= minimum:
            yield (n,)
        return
    for a in range(minimum, n // k + 1):
        for rest in parts(n - a, k - 1, a):
            yield (a,) + rest


def certificate(q, shape, x, y):
    n = sum(shape)
    edges = [set() for _ in range(n)]
    positions = []
    for i, size in enumerate(shape):
        start = sum(shape[:i])
        positions.extend(4 * j + i for j in range(size))
        for j in range(start, start + size - 1):
            edges[j].add(j + 1)
            edges[j + 1].add(j)
    edges[x].add(y)
    edges[y].add(x)

    def routes(start):
        seen = {start: (start,)}
        visit = deque([start])
        while visit:
            u = visit.popleft()
            for v in sorted(edges[u] - seen.keys()):
                seen[v] = seen[u] + (v,)
                visit.append(v)
        return seen

    paths = [routes(start) for start in range(n)]
    balls = {
        (radius, start): sum(1 << v for v, route in seen.items() if len(route) <= radius + 1)
        for start, seen in enumerate(paths) for radius in range(q)
    }
    center_options = {
        (radius, v): tuple(sorted(
            (u for u in range(n) if balls[radius, u] & (1 << v)),
            key=lambda u: (-balls[radius, u].bit_count(), u)))
        for radius in range(q) for v in range(n)
    }

    @lru_cache(None)
    def solve(uncovered, counts):
        if uncovered.bit_count() <= counts[0]:
            return tuple((0, i) for i in range(n) if (uncovered >> i) & 1)
        if uncovered.bit_count() > sum(
            count * max((balls[r, i] & uncovered).bit_count() for i in range(n))
            for r, count in enumerate(counts)
        ):
            return None
        v = (uncovered & -uncovered).bit_length() - 1
        for r in reversed(range(q)):
            if not counts[r]:
                continue
            seen = set()
            for u in center_options[r, v]:
                contribution = uncovered & balls[r, u]
                if contribution in seen:
                    continue
                seen.add(contribution)
                new_counts = (*counts[:r], counts[r] - 1, *counts[r + 1 :])
                remainder = solve(uncovered ^ contribution, new_counts)
                if remainder is not None:
                    return ((r, u), *remainder)
        return None

    solution = solve((1 << n) - 1, (4,) * q)
    assert solution is not None, (q, shape, x, y)
    chosen = [[] for _ in range(q)]
    for radius, center in solution:
        chosen[radius].append(center)
    centers = [u for row in chosen for u in row + [0] * (4 - len(row))]
    visits = []
    for v in range(n):
        age = next(j for j, center in enumerate(centers) if balls[j // 4, center] & (1 << v))
        route = paths[centers[age]][v][1:]
        visits.append((age, *(positions[u] for u in route + (v,) * (2 - len(route)))))
    return (pack([positions[u] for u in centers], 144),
            pack([age + 12*a + 12*144*b for age,a,b in visits], 12*144**2))


def pack(values, radix):
    return sum(value * radix**i for i, value in enumerate(values))


def lean_array(values):
    return "#[" + ", ".join(map(str, values)) + "]"


out = []
exceptions = []
for q in (2,3):
    n = 4*q*q
    all_compositions = compositions(q)
    table = []
    for a in range(n//4+1):
        rows = []
        for b in range(a,(n-a)//3+1):
            codes = []
            for c in range(b,(n-a-b)//2+1):
                shape = a,b,c,n-a-b-c
                if a and shape not in all_compositions:
                    exceptions.append((q,shape))
                codes.append(all_compositions.get(shape,0))
            rows.append(lean_array(codes))
        name = f"pack{n}first{a}"
        out.append(f"private def {name} : Array (Array Nat) := " + lean_array(rows))
        table.append(name)
    out.append(f"def smallPack{n} : Array (Array (Array Nat)) := " + lean_array(table))

out.append("def smallExceptionalProfiles : Array (Nat × Nat × Nat × Nat × Nat) := " +
    lean_array([tuple([q,*shape]) for q,shape in exceptions]))
sizes = []
for profile, (q,shape) in enumerate(exceptions):
    n = sum(shape)
    rows = []
    for x in range(shape[0]):
        certificates = [certificate(q,shape,x,y) for y in range(shape[0],n)]
        rows.append(lean_array(certificates))
    name = f"exception{profile}"
    out.append(f"private def {name} : Array (Array (Nat × Nat)) := " + lean_array(rows))
    sizes.append(name)
out.append("def smallExceptionalCalendars : Array (Array (Array (Nat × Nat))) := " + lean_array(sizes))
Path(sys.argv[1]).write_text("\n\n".join(out) + "\n")
print(exceptions)
print(sum(shape[0]*(sum(shape)-shape[0]) for _,shape in exceptions), "exceptional calendars")
