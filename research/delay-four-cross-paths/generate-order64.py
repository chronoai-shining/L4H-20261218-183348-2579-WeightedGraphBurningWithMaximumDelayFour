from collections import deque
from pathlib import Path
import sys

PATHS = (range(56), range(56, 58), range(58, 60), range(60, 64))
AGES = tuple(range(16))


def widths(ages):
    return sum(2 * (j // 4) + 1 for j in ages)


def split_windows(pool):
    options = {0: ()}
    for j in pool:
        options |= {size + 2 * (j // 4) + 1: ages + (j,) for size, ages in options.items()}
    return options


def tile(sources, ages, start):
    for j in ages:
        sources[j] = min(55, start + j // 4)
        start += 2 * (j // 4) + 1


def find_main_source(sources, attachment, depth):
    pool = tuple(j for j in AGES[:-1] if j not in sources)
    options = split_windows(pool)
    for left_size, left_ages in options.items():
        right_size = widths(pool) - left_size
        lo = max(0, attachment - (3 - depth), 55 - right_size - 3)
        hi = min(55, attachment + (3 - depth), left_size + 3)
        if lo <= hi:
            sources[15] = lo
            tile(sources, left_ages, 0)
            tile(sources, (j for j in pool if j not in left_ages), 56 - right_size)
            return
    raise ValueError(f"No placement with depth {depth} at {attachment}")


def make_sources(x, y):
    if y < 60:
        other = PATHS[2] if y < 58 else PATHS[1]
        sources = {0: other[0], 1: other[1], 2: 63, 4: 61}
        find_main_source(sources, x, 2)
    elif y in (61, 62):
        sources = dict(enumerate(range(56, 60)))
        find_main_source(sources, x, 3)
    elif 0 < x < 55:
        far = 63 if y == 60 else 60
        sources = {0: 56, 1: 57, 2: far, 4: 58}
        find_main_source(sources, x, 3)
    else:
        sources = dict(enumerate(range(56, 60)))
        sources[11] = 61 if y == 60 else 62
        tile(sources, (j for j in AGES if j not in sources), int(x == 0))
    return tuple(sources[j] for j in AGES)


def routes(x, y, start):
    adjacency = [set() for _ in range(64)]
    for a, b in [(j, j + 1) for path in PATHS for j in path[:-1]] + [(x, y)]:
        adjacency[a].add(b)
        adjacency[b].add(a)
    steps = {start: (start,)}
    queue = deque([start])
    while queue:
        vertex = queue.popleft()
        for other in adjacency[vertex] - steps.keys():
            steps[other] = steps[vertex] + (other,)
            queue.append(other)
    return steps


def pack(values, radix):
    return sum(value * radix**i for i, value in enumerate(values))


def certificate(x, y):
    sources = make_sources(x, y)
    paths = [routes(x, y, start) for start in sources]
    ages = []
    intermediates = []
    for vertex in range(64):
        j = next(j for j in AGES if vertex in paths[j] and len(paths[j][vertex]) <= j // 4 + 1)
        route = paths[j][vertex][1:]
        ages.append(j)
        intermediates.extend(route + (vertex,) * (3 - len(route)))
    return f"({pack(sources, 64)}, {pack(ages, 16)}, {pack(intermediates, 64)})"


def render():
    rows = []
    for y in range(56, 64):
        entries = [certificate(x, y) for x in range(56)]
        rows.append(f"private def contact{y - 56} : Array (Nat × Nat × Nat) := #[\n  " + ",\n  ".join(entries) + "\n]\n")
    names = ", ".join(f"contact{k}" for k in range(8))
    return "\n".join(rows) + f"\ndef order64Certificates : Array (Array (Nat × Nat × Nat)) := #[{names}]\n"


Path(sys.argv[1]).write_text(render())
print("448 calendars checked by graph distances")
