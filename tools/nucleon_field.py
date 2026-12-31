#!/usr/bin/env python3
"""What the electric field of the three quarks costs, by number (src/HadronAction/FieldPillars.lean). No measured number goes in.

The quarks move as in tools/nucleon_scaling.py, for the price of a link and the length of a place that the row of the proton and its
radius fix (tools/nucleon_no_box.py: 1.636 and 1.084 fm). The field is on the silent links: for two unit charges it costs 1/Z times
4 pi G over a place, with G the inverse of the sum over the twelve links. S is a charge by itself, K the mean over the pairs.

    python3 tools/nucleon_field.py [N ...]
"""
import contextlib, io, pathlib, sys
import numpy as np
tool = (pathlib.Path(__file__).resolve().parent / "nucleon_scaling.py").read_text().replace('    print(f"N {N}', '    out.append((r, pr)); print(f"N {N}')
ALONE, PLACE, UNIT = 2.8162, 1.084, 197.32698 / 137.0359992  # 4 pi G at one place on the endless lattice, fm, MeV fm
for N in map(int, sys.argv[1:] or [8, 10, 12]):
    sys.argv = ["x", str(N), "1.636"]; g = {"out": []}
    with contextlib.redirect_stdout(io.StringIO()): exec(tool, g)
    r, pr = g["out"][0]; V = N**3; x = g["x"]
    lam = 2 * (1 - np.cos(g["u"])).sum(-1)
    G = 8 * np.pi * np.fft.fftn(np.where(lam > 1e-9, 1 / np.where(lam > 1e-9, lam, 1), 0).reshape((N,) * 3)).real.ravel() / V
    K = np.mean([pr.sum(1) @ G, pr.sum(0) @ G, sum((pr[j] * G[g["idx"](x[j] - x)]).sum() for j in range(V))]) + ALONE - G[0]
    m = UNIT / PLACE; S = ALONE
    print(f"N {N}: S {S * m:.2f} K {K * m:.2f} MeV. Proton {S / 2 * m:.2f}, neutron {(S - K) / 3 * m:.2f}, less {(S + 2 * K) / 6 * m:.3f}. "
          f"Sigma- less Sigma+ {(K - S) / 3 * m:.2f}, Xi- less Xi0 {(4 * K - S) / 6 * m:.2f}")
