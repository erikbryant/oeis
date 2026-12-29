from collections import defaultdict
import sys

def roll(s, d): # s = (top, north, east) face labels; opposite faces sum to 7
    t, n, e = s
    if d == 0: return (7-n, t, e)    # roll north
    if d == 1: return (n, 7-t, e)    # roll south
    if d == 2: return (7-e, n, t)    # roll east
    return (e, n, 7-t)               # roll west

def a(n):
    cur = {(0, 0, (1, 2, 3)): 1}
    for _ in range(2*n):
        nxt = defaultdict(int)
        for (x, y, s), c in cur.items():
            for d, (dx, dy) in enumerate(((0, 1), (0, -1), (1, 0), (-1, 0))):
                nxt[(x+dx, y+dy, roll(s, d))] += c
        cur = nxt
    return cur.get((0, 0, (1, 2, 3)), 0)

last = int(sys.argv[1]) if len(sys.argv) > 1 else 20

for n in range(last + 1):
    print(n, a(n), flush=True)
