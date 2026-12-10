#!/usr/bin/env python3
"""Audit carrier-phase sums without fitting a mode, root, path, or angle.

Read the literal Lean carrier/root data rather than a second lattice placement.
The aligned basis pairs native classes cyclically. The existing hada after flip
on the second factor gives the equal-class chart (all 240 roots checked).
This coordinate chart does not identify physical outer walls or event paths.
The finite operations follow GenerationCurrent.shift_false_then_glue: g -> g-1,
shift the false factor by a carrier of class g+1, then translate BOTH factors
by a common-class E8 glue root of class g-1. The two-factor chart is the
GenerationSector label chart, not an identification of D4 sectors with Sites
outer walls. Generation states have unequal glue classes and are not E8 roots.

Enumerate all minimal-carrier realizations. A lexicographic closed example is
an algebraic certificate only, never a selected physical execution. Endpoint
angles are printed separately: an affine translation has no rotation operator
or complex phase. Vector theta / spinor theta/2 is used ONLY in explicitly
unassigned borrowing tests, not asserted for a glue translation or a D4 class.
AlignedSpinLift's spacetime spin factor is distinct from internal carrier labels.

The comparisons (including measured gamma) stay in tools. No Lean value is
changed and no e8p row or CyclePhase module is justified by this audit. A free
walk-mode family is displayed exhaustively in JSON/--all-modes; hits are not a
mode-selection rule. The 43-tick/one-refresh window is not the duration of a
label event without the missing joint execution in SubstrateSchedule.

Run: python3 tools/cycle_carrier_phase.py [--json | --all-modes]
Standard library only. All finite lattice checks are exact rational arithmetic;
angles and pulls are floating-point diagnostics, not certified Lean bounds.
"""
from __future__ import annotations

import argparse
import ast
from collections import Counter, defaultdict
from fractions import Fraction as Q
import itertools
import json
import math
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]


def declaration(path, name):
    text = (ROOT / path).read_text()
    match = re.search(r"^(?:noncomputable )?(?:def|abbrev|theorem) " + re.escape(name) + r"\b", text, re.M)
    if match is None:
        raise ValueError(f"missing Lean declaration: {path}:{name}")
    stop = re.search(r"\n(?:def|abbrev|theorem|lemma|namespace|end) ", text[match.end():])
    block = text[match.start():match.end() + stop.start()] if stop else text[match.start():]
    return block, f"{path}:{text[:match.start()].count(chr(10)) + 1}"


def literal(path, name):
    block, _ = declaration(path, name)
    start = block.index("[", block.index(":="))
    depth = 0
    for end in range(start, len(block)):
        depth += (block[end] == "[") - (block[end] == "]")
        if depth == 0:
            return block[start:end + 1]
    raise ValueError(f"unclosed literal: {name}")


def matrix_literal(path, name, transpose=False):
    raw = literal(path, name)
    if ";" in raw:
        rows = [[int(x) for x in re.findall(r"-?\d+", row)] for row in raw[1:-1].split(";")]
    else:
        rows = ast.literal_eval(raw.replace("!", ""))
    assert rows and all(len(row) == len(rows[0]) for row in rows)
    return list(map(list, zip(*rows))) if transpose else rows


def matmul(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def matvec(a, b):
    return tuple(sum(x*y for x, y in zip(row, b)) for row in a)


def transpose(a):
    return list(map(list, zip(*a)))


def identity(n):
    return [[Q(i == j) for j in range(n)] for i in range(n)]


def inverse(a):
    n = len(a)
    w = [list(map(Q, row)) + ident for row, ident in zip(a, identity(n))]
    for k in range(n):
        pivot = next(i for i in range(k, n) if w[i][k])
        w[k], w[pivot] = w[pivot], w[k]
        scale = w[k][k]
        w[k] = [x/scale for x in w[k]]
        for i in range(n):
            if i != k:
                scale = w[i][k]
                w[i] = [x-scale*y for x, y in zip(w[i], w[k])]
    return [row[n:] for row in w]


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def glue(y):
    # Channels.glueClass; c=0,1,2 below means CarrierEvents.classLabel c=c+1.
    if all(x % 2 == 0 for x in y):
        return (sum(y)//2) % 2
    if all(x % 2 != 0 for x in y):
        return 2 if sum(y) % 4 == 0 else 3
    return 4


def norm(y):
    return sum(x*x for x in y)


def endpoint_angle(a, b):
    cosine = sum(x*y for x, y in zip(a, b)) / math.sqrt(float(norm(a)*norm(b)))
    return round(math.degrees(math.acos(max(-1., min(1., float(cosine))))), 9)


def geometry():
    gram = matrix_literal("src/PMSubstrate/Lattices.lean", "gram")
    basis = matrix_literal("src/PMSubstrate/Channels.lean", "sectorBasis", transpose=True)
    d4 = matrix_literal("src/PMSubstrate/Channels.lean", "d4Basis")
    expected = matrix_literal("src/PMSubstrate/Channels.lean", "d4d4")
    assert matmul(matmul(transpose(basis), gram), basis) == expected
    inv = inverse(d4)
    to_dual = [[(inv[i % 4][j % 4]/2 if i//4 == j//4 else Q(0))
                for j in range(8)] for i in range(8)]
    placement = matmul(basis, to_dual)
    # ChannelSymmetry.hada after flip identifies the abstract equal-class glue
    # chart with this aligned placement. This is a chart, not wall transport.
    hadamard = [[1,1,1,1], [1,1,-1,-1], [1,-1,1,-1], [1,-1,-1,1]]
    triality = lambda v: matvec(hadamard, (-v[0],)+tuple(v[1:]))
    carry = lambda v: tuple(Q(x, 2) for x in triality(v))
    embed = lambda u, v: matvec(placement, u + carry(v))
    codes = ast.literal_eval(literal("src/PMKAutomaton/Machine/ClockRing.lean", "rootCodes"))
    roots = {tuple((code//13**i) % 13 - 6 for i in range(8)) for code in codes}
    ip = lambda a, b: sum(x*y for x, y in zip(a, matvec(gram, b)))
    assert len(roots) == 240 and all(ip(r, r) == 2 for r in roots)
    box = list(itertools.product(range(-2, 3), repeat=4))
    carriers = [sorted(y for y in box if norm(y) == 4 and glue(y) == c+1) for c in range(3)]
    assert list(map(len, carriers)) == [8, 8, 8]
    zero = (0,)*4
    sector_roots = [y for y in box if norm(y) == 8 and glue(y) == 0]
    reconstructed = {embed(y, zero) for y in sector_roots} | {embed(zero, y) for y in sector_roots}
    reconstructed |= {embed(u, v) for bank in carriers for u in bank for v in bank}
    assert reconstructed == roots  # All 240 roots, including the 192 glue roots.

    def states(g):
        return [(u, v) for u in carriers[(g+1) % 3] for v in carriers[(g-1) % 3]]

    ops = {g: defaultdict(list) for g in range(3)}
    hist = {c: Counter() for c in range(3)}
    counts = [0]*3
    for g in range(3):
        a, b = (g-1) % 3, (g+1) % 3
        intermediate = set(carriers[g])
        for u, v in states(g):
            assert embed(u, v) not in roots  # Unequal-class generation chart.
            for h in carriers[b]:
                mid = add(v, h)
                if mid not in intermediate:
                    continue
                for s in carriers[a]:
                    unew = add(u, s)
                    if unew not in intermediate:
                        continue
                    for t in carriers[a]:
                        vnew = add(mid, t)
                        if vnew not in carriers[b]:
                            continue
                        root = embed(s, t)
                        assert root in roots and all(x.denominator == 1 for x in root)
                        assert add(add(embed(u, v), embed(zero, h)), root) == embed(unew, vnew)
                        target = (unew, vnew)
                        ops[g][(u, v)].append((target, h, root))
                        hist[b][(endpoint_angle(u, unew), endpoint_angle(v, vnew))] += 1
                        counts[b] += 1

    start = states(0)[0]  # Certificate order only; no angular/data selection.
    witness = None
    for e1 in ops[0][start]:
        for e2 in ops[2][e1[0]]:
            for e3 in ops[1][e2[0]]:
                if e3[0] == start:
                    witness = [e1, e2, e3]
                    break
            if witness:
                break
        if witness:
            break
    assert witness is not None
    trace, previous = [], start
    for g, (target, h, root) in zip([0, 2, 1], witness):
        trace.append(dict(label_before=g, label_after=(g-1) % 3, carrier_class=(g+1) % 3,
                          shift_wall=False, shift_carrier_doubled=h,
                          single_wall_shift_E8=embed(zero, h), glue_root_E8=root,
                          source_doubled=previous, target_doubled=target,
                          source_E8=embed(*previous), target_E8=embed(*target),
                          operation="affine shift then affine E8 translation; no assigned rotation/phase"))
        previous = target
    assert previous == start
    assert all(norm(tuple(-2*x for x in v)) == 16 for v in carriers[0])
    # weak's vector-bank sign exchange is NOT any one of the minimal-carrier shifts.
    return dict(equal_glue_chart="ChannelSymmetry.hada after flip on second factor; coordinate chart only",
                root_count=len(roots), sector_roots_each=len(sector_roots),
                carrier_counts=list(map(len, carriers)), primitive_counts_by_class=counts,
                endpoint_angles_not_phases={str(c): [{"left_deg": k[0], "right_deg": k[1], "count": n}
                    for k, n in sorted(hist[c].items())] for c in range(3)},
                closed_example=trace, selected_physical_path=False,
                weak=dict(moved_vector_bank=8, fixed_other_vector_bank=8,
                          contains_spinor_carriers=False, sign_flip_displacement_norm4=16,
                          minimal_carrier_displacement_norm4=4, sign_flip_is_minimal_shift=False))


def native_rotations():
    path = "src/PMKAutomaton/Machine/CarrierWeyl.lean"
    raw = literal(path, "realMatrix")
    matrices = [[[int(x) for x in re.findall(r"-?\d+", row)] for row in block.split(";")]
                for block in re.findall(r"!!\[([^\]]+)\]", raw)]
    words = ast.literal_eval(literal(path, "word"))
    simple = matrix_literal("src/PMSubstrate/ChannelSymmetry.lean", "simple")
    out = []
    for idx, (matrix, word) in enumerate(zip(matrices, words)):
        root_word = identity(4)
        for j in word:
            r = simple[j]
            reflection = [[Q(i == k)-r[i]*r[k] for k in range(4)] for i in range(4)]
            root_word = matmul(root_word, reflection)
        assert root_word == matrix
        assert matmul(matrix, transpose(matrix)) == identity(4)
        assert len(word) % 2 == 0
        square = matmul(matrix, matrix)
        trace = sum(matrix[i][i] for i in range(4))
        trace2 = sum(square[i][i] for i in range(4))
        total_cos, square_cos = Q(trace, 2), Q(trace2+4, 4)
        disc = max(0., float(2*square_cos-total_cos**2))
        cosines = [(float(total_cos)+sign*math.sqrt(disc))/2 for sign in [1, -1]]
        angles = [round(math.degrees(math.acos(max(-1., min(1., x)))), 9) for x in cosines]
        out.append(dict(generator=idx, word=word, orthogonal_plane_angles_deg=angles,
                        assigned_to_generation_change=False))
    assert len(out) == 6
    return out


def comparison(choice, source, phases, kind):
    raw = sum(phases)
    principal = (raw+180) % 360-180
    cp_magnitude = abs(principal)  # conjugate orientation changes the sign, not this magnitude.
    return dict(choice=choice, source=source, per_class_phases_deg=phases,
                unwrapped_sum_deg=raw, principal_signed_deg=principal,
                phi_cycle_deg=cp_magnitude, pull=(cp_magnitude-65.9)/3.4,
                status=kind, admitted_event_phase=False)


def report():
    geometry_data = geometry()
    rotations = native_rotations()
    fixed = [
        comparison("zero node rotation", "WallRestPhase.no_marker_returns / uniform zero mode (not an event rotation)",
                   [180., 0., 0.], "unassigned identity borrowing"),
        comparison("node half-turn", "HalfTurnAperture.half_turn_measure; WallRestPhase.refresh_reverses",
                   [180., 90., 90.], "unassigned angle borrowing: theta/2 on the spinor edges"),
        comparison("native one-plane half-turn", "CarrierWeyl.realMatrix generators 0..3: plane angles (0, pi)",
                   [180., 90., 90.], "class-preserving internal operation, not an assigned node hop"),
        comparison("fundamental walk phase as one-tick rotation", "WallRestPhase.gap 43 = pi/43",
                   [180., 90/43, 90/43], "unassigned clock and rotation identification"),
        comparison("fundamental walk phase over a refresh", "WallRestPhase.one_period_phase = pi (already a phase)",
                   [180., 180., 180.], "unassigned eigenmode borrowing; do not halve a phase again"),
    ]
    modes = [comparison(f"one-tick mode k={k}", "WallRestPhase.one_spectrum; CyclicSpectrum.modeValue",
                        [180., 90*k/43, 90*k/43], "FREE mode index and unassigned rotation/clock bridge")
             for k in range(86)]
    # All modes are reported, not an optimization or fit. No branch is admitted.
    baseline, _ = declaration("src/PMSubstrate/Impedance.lean", "baseline")
    d, delta, nu, sigma, chi = map(int, re.search(r"⟨([^⟩]+)⟩", baseline).group(1).split(","))
    rm, node = d*delta, 2*nu
    z = math.pi*delta + chi - 1/(rm-sigma) - chi/delta + chi*(rm-sigma)/(node**3*sigma*rm) + 1/((nu+sigma+chi+2*d)*(sigma+1)*delta**2)
    k0, k1, k2 = math.pi/(nu-chi), 1/(2*z+math.pi), (math.pi+chi)/(z-d*math.pi)
    refs = dict(supplied_delta_deg=math.degrees(math.atan(sigma/chi)),
                triangle_deg=67.73,  # Task benchmark; current leading conductances differ.
                current_conductance_triangle_deg=math.degrees(math.acos(k1/(k0*k2))),
                measured_gamma_deg=65.9, measured_sigma_deg=3.4)
    for row in fixed + modes:
        row["difference_from_delta_deg"] = row["phi_cycle_deg"]-refs["supplied_delta_deg"]
        row["difference_from_triangle_deg"] = row["phi_cycle_deg"]-refs["triangle_deg"]
    refs["delta_pull"] = (refs["supplied_delta_deg"]-65.9)/3.4
    refs["triangle_pull"] = (refs["triangle_deg"]-65.9)/3.4
    sources = [("src/PMSubstrate/ChannelSymmetry.lean", "hada"), ("src/PMSubstrate/ChannelSymmetry.lean", "flip"), ("src/PMSubstrate/Lattices.lean", "gram"), ("src/PMSubstrate/Channels.lean", "d4Basis"),
               ("src/PMSubstrate/Channels.lean", "sectorBasis"), ("src/PMSubstrate/Channels.lean", "glueClass"),
               ("src/PMKAutomaton/Machine/ClockRing.lean", "rootCodes"),
               ("src/PMKAutomaton/Machine/CarrierEvents.lean", "classLabel"),
               ("src/PMKAutomaton/Machine/CarrierWeyl.lean", "realMatrix"),
               ("src/PMFlavor/GenerationCurrent.lean", "shift_false_then_glue"),
               ("src/PMConstants/CarrierActions.lean", "weak"),
               ("src/PMFlavor/RefreshLabel.lean", "refresh_not_label_change"),
               ("src/PMSubstrate/Impedance.lean", "baseline")]
    return dict(sources=[declaration(p, n)[1] for p, n in sources], geometry=geometry_data,
                native_rotation_inventory=rotations, comparisons=fixed, all_one_tick_modes=modes,
                free_mode_hits=[m["choice"] for m in modes if 60 <= m["phi_cycle_deg"] <= 72],
                benchmarks=refs, eligible_parameter_free_candidate=False,
                verdict="No event rotation, spin eigenstate, lift or timing is assigned. Fixed unassigned borrowings miss 60..72; free mode hits select nothing. Actual carrier-sum holonomy remains undetermined, not disproved.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--all-modes", action="store_true")
    args = parser.parse_args()
    data = report()
    if args.json:
        print(json.dumps(data, indent=2, default=str))
        return
    print("Exact lattice checks:", data["geometry"]["root_count"], "E8 roots; carrier counts", data["geometry"]["carrier_counts"])
    print("Minimal affine realizations by class:", data["geometry"]["primitive_counts_by_class"])
    print("Canonical closed example (certificate only; class order 1,0,2 on wall false):")
    for step in data["geometry"]["closed_example"]:
        print(f"  {step['label_before']}->{step['label_after']}: carrier {step['shift_carrier_doubled']}; E8 glue root {tuple(map(str, step['glue_root_E8']))}")
    print("\nEndpoint angles are not phases:", data["geometry"]["endpoint_angles_not_phases"])
    print("Native proper rotations, two orthogonal plane angles:")
    for rotation in data["native_rotation_inventory"]:
        print(f"  g={rotation['generator']}: {rotation['orthogonal_plane_angles_deg']}; no event assignment")
    print("\nUNASSIGNED borrowing tests. Phase order: vector class 0, spinor 1, spinor 2.")
    print("| choice | source | per-change phases (deg) | Phi_cycle magnitude (deg) | pull | delta difference | triangle difference |")
    print("|---|---|---|---:|---:|---:|---:|")
    for row in data["comparisons"] + (data["all_one_tick_modes"] if args.all_modes else []):
        phases = ", ".join(f"{v:.6f}" for v in row["per_class_phases_deg"])
        print(f"| {row['choice']} | {row['source']} | {phases} | {row['phi_cycle_deg']:.6f} | {row['pull']:+.3f} | {row['difference_from_delta_deg']:+.3f} | {row['difference_from_triangle_deg']:+.3f} |")
    print("\nBenchmarks (comparison only):", data["benchmarks"])
    print("Free one-tick mode hits (not selected; ALL 86 available with --all-modes / --json):", data["free_mode_hits"])
    print(data["verdict"])
    print("Missing adjacency fact: admitted joint execution identifies class-2 first-step carrier/wall/slot with reference maintenance, and realizes class-1 as one node entry plus one exit.")
    print("\nLean sources:")
    for source in data["sources"]:
        print(" ", source)


if __name__ == "__main__":
    main()
