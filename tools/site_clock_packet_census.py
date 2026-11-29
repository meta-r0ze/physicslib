#!/usr/bin/env python3
"""Stored per-site clock-reading one-site phase-change census, not a physical vacuum census.

Usage: python3 tools/site_clock_packet_census.py OUTPUT.csv
Checks all 43 error sites, all 42 nonzero relative offsets, and all 43*43*2
initial phase/position/direction states per profile. CSV stores the site-zero
normalization; every other site's grouped results are independently checked.
Historical comparison from git 9df4480; the stored-field model is retired.
Markers are spectators for routing. The phase chart in this script is not
a native clock identification or a premise of the amplitude particle work.
"""
from collections import Counter
from fractions import Fraction
import csv
import random
import sys


def census(error_site):
    rows = []
    for offset in range(1, 43):
        seen = set()
        for phase in range(43):
            for position in range(43):
                for direction in (0, 1):
                    initial = (phase, position, direction)
                    if initial in seen:
                        continue
                    state = initial
                    period = turns = drift = parity = visited = 0
                    while True:
                        seen.add(state)
                        t, x, d = state
                        turn = (t + (offset if x == error_site else 0)) % 43 == 0
                        d ^= turn
                        velocity = 1 - 2*d
                        parity ^= 1 << x
                        visited |= 1 << x
                        period += 1
                        turns += turn
                        drift += velocity
                        state = ((t+1) % 43, (x+velocity) % 43, d)
                        if state == initial:
                            break
                    marker_factor = 2 if parity else 1
                    rows.append((offset, period*marker_factor, turns*marker_factor,
                                 str(Fraction(turns*43, period)), drift*marker_factor,
                                 visited.bit_count(), period))
        assert len(seen) == 3698
    return rows


def grouped(rows):
    counts = Counter()
    for _, period, turns, average, drift, visited, states in rows:
        counts[period, turns, average, drift, visited] += states
    return counts


rows = census(0)
expected = grouped(rows)
for site in range(1, 43):
    assert grouped(census(site)) == expected, site
assert sum(expected.values()) == 155316
with open(sys.argv[1], 'w') as output:
    writer = csv.writer(output)
    writer.writerow(['offset', 'period', 'turns', 'average', 'displacement',
                     'visited', 'compact_cycle_states'])
    writer.writerows(rows)
print('All 43 sites checked: 6,678,588 compact initial states; normalized groups:', expected)

# Independent native clock-array/marker simulation. Reads the clock at the
# packet site, then advances every local clock; uses no compact phase update.
allowed = {(e, period, turns, drift) for e, period, turns, _, drift, _, _ in rows}
rng = random.Random(20261127)
for sample in range(300):
    error_site = sample % 43
    offset = rng.randrange(1, 43)
    phase, x, d = rng.randrange(43), rng.randrange(43), rng.randrange(2)
    clocks = tuple((phase + (offset if j == error_site else 0)) % 43 for j in range(43))
    markers = rng.randrange(1 << 43)
    original = clocks, x, d, markers
    turns = drift = 0
    for period in range(1, 173):
        turn = clocks[x] == 0
        d ^= turn
        turns += turn
        markers ^= 1 << x
        velocity = 1 - 2*d
        drift += velocity
        x = (x+velocity) % 43
        clocks = tuple((value+1) % 43 for value in clocks)
        if (clocks, x, d, markers) == original:
            break
    else:
        raise AssertionError('No native return')
    assert (offset, period, turns, drift) in allowed
print('300 independent full-native-array simulations passed')
