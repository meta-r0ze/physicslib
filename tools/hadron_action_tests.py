#!/usr/bin/env python3
"""Structural countermodels and candidate bills; no measured input or fitted price.

Run from the repository root. These are candidate readings, not admitted executions.
"""
import json
import math
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import spin_level_occupancy as pm


def run():
    # Persistence lower-bounds reserve. Even bounded feedback leaves surplus unbounded.
    reserve = lambda n, supply, work: 3 + n * (supply - work)
    assert all(reserve(n, 2, 1) >= 0 for n in range(1001))
    assert reserve(1000, 2, 1) > 1000
    # Selecting spent work under a fixed supply minimizes work, not surplus.
    spent = min([0, 1, 2])
    assert spent == 0 and reserve(1000, 2, spent) == 2003
    # Selecting supply works only when cheaper persistent alternatives exist.
    demand = 1.5
    discrete_supply = min(s for s in [1, 2, 3] if demand <= s)
    assert discrete_supply == 2 and discrete_supply > demand
    # A finite store with discarded excess does not force supply = work.
    store, discarded = 0, 0
    for _ in range(100):
        before = store + 2 - 1
        store = min(3, before)
        discarded += before - store
    assert store == 3 and discarded == 97
    # Under exact conservation, selection of continuously trimmable supply closes.
    supply = demand
    assert all(reserve(n, supply, demand) == 3 for n in range(1001))

    line = math.pi * pm.DELTA  # electron-mass currency per refresh; pm.LINE is MeV.
    rows = {}
    for name, mass in [('proton', pm.PROTON), ('neutron', pm.NEUTRON),
                       ('Delta_from_proton', pm.PROTON + 4.5 * line)]:
        equivalents = mass / line
        reserved = math.ceil(equivalents)
        phase = mass / pm.DELTA
        # K = cone cardinality is only a tested reading; c = cell event fraction
        # has NOT been shown to price a phase operation.
        hold_bill = pm.TOLL * pm.DELTA**2 / pm.DELTA
        rows[name] = dict(mass=mass, phase_per_tick=phase,
                         occupied_line_equivalents=equivalents,
                         minimum_integer_lines=reserved,
                         line_surplus_per_refresh=reserved * line - mass,
                         capacity_per_tick=reserved * math.pi,
                         hold_K=pm.DELTA**2, cell_fraction_c=pm.TOLL,
                         candidate_hold_action_per_tick=hold_bill,
                         candidate_phase_gap=phase-hold_bill)
        assert reserved > 1 and 0 < reserved*line-mass < line
        assert hold_bill < phase
        assert not math.isclose(equivalents, round(equivalents))
    # Pair reservations need not be fully occupied. No extra spin is added to N.
    assert 4.5 < 9 and math.isclose(rows['Delta_from_proton']['occupied_line_equivalents']
                                  - rows['proton']['occupied_line_equivalents'], 4.5)
    return dict(countermodels='passed: persistence, wrong price, discrete supply, spill',
                line_per_refresh=line, f_per_tick=1/pm.DELTA,
                spin_reading=dict(reserved=9, nucleon_occupied=4.5, delta_occupied=9),
                bills=rows)


if __name__ == '__main__':
    print(json.dumps(run(), indent=2))
