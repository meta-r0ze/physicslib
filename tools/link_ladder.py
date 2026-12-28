"""How far is one link phase from an oscillator (`E8Transitions.LinkLadder`), by number. No measured number goes in.

One whole number j with the price a j^2 / 2, and its phase with the spring b (1 - cos). s = sqrt(a / b) is the only size that matters.
weight: the squared strength of the step up from the level n, |<n+1| raise |n>|^2 / 2s. An oscillator has n + 1.
simple: n + 1 - (n + 1)^2 s / 4, from the mean spring (2 i + 1) s / 4 of each level.
"""
import numpy as np


def ladder(s, size=400):
    j = np.arange(-size, size + 1)
    up = np.diag(np.ones(2 * size), -1)
    price = np.diag(s * s * j ** 2 / 2.) + np.eye(2 * size + 1) - (up + up.T) / 2
    e, v = np.linalg.eigh(price)
    lift = s * np.diag(j.astype(float)) - (up.T - up) / 2
    m = v.T @ lift @ v
    return e, np.array([m[n + 1, n] ** 2 / (2 * s) for n in range(300)])


if __name__ == "__main__":
    for s in (.01, .03, .1, .3):
        e, w = ladder(s)
        under = min(int((e < 2).sum()) - 2, 200)  # steps between levels under the top of the spring
        top = int(np.argmax(w[:under]))
        print("s", s, "| steps under the top of the spring", under, "| largest weight there", round(w[top], 2), "at n", top, "| times s", round(w[top] * s, 2))
        show = [n for n in (0, 1, 2, 5, 10, 20, 40) if n < under]
        for n in show:
            print("   n", n, "oscillator", n + 1, "weight", round(w[n], 4), "simple", round(n + 1 - (n + 1) ** 2 * s / 4, 4))
