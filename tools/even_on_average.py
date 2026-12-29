"""A share that falls alike on average, with two contents for each site and an update that loses nothing (E8Transitions.FreeShare).
Not E8: a toy on a ring. Each site is free or used; new = g(left, here, right) + (what was there a tick ago), modulo two, with a g that is not linear. It can be run back.
An exactly even start comes back. A start that is even only on average levels off and does not come back in any time looked at."""
import numpy as np


def run(now, was, ticks):
    for _ in range(ticks):
        now, was = np.roll(now, 1) ^ (now | np.roll(now, -1)) ^ was, now
    return now, was


rng = np.random.default_rng(1)
n = 2**20 + 7
start = [(rng.random(n) < .02).astype(np.uint8) for _ in range(2)]
for t in (0, 1, 2, 4, 8, 11, 16, 23, 32, 47, 64, 95, 128, 200, 256, 400, 512, 1000):
    s, _ = run(*start, t)
    left, right = s[: n // 2].mean(), s[n // 2 :].mean()
    print(f"tick {t}: free share {1 - s.mean():.4f}, left half {1 - left:.4f}, right half {1 - right:.4f}")
now, was = run(*start, 300)
back = run(was, now, 300)
print("runs back to the start:", (back[0] == start[1]).all() and (back[1] == start[0]).all())
even = [np.ones(12, np.uint8), np.zeros(12, np.uint8)]
print("exactly even start, free share for each tick:", [int(1 - run(*even, t)[0][0]) for t in range(12)])
print("a refresh with no free service, at the share 1/1090:", round((1 - 1 / 1090) ** 688, 3))
