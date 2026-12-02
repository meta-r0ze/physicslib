#!/usr/bin/env python3
"""Invert the Lean-exported light spectrum; comparisons only, no fitted src values."""
import argparse
import json
from decimal import Decimal, localcontext
from fractions import Fraction
from pathlib import Path


def fraction(value):
    return Fraction(value)


def decimal(value):
    return Decimal(value.numerator) / Decimal(value.denominator)


def poly(coefficients, x):
    result = 0
    for c in reversed(coefficients):
        result = result * x + c
    return result


def coefficients(samples):
    """Exact Newton interpolation; Lean proves degree <=14. Five held-out samples validate decoding."""
    if len(samples) != 20:
        raise ValueError("expected twenty Lean samples")
    values = [fraction(x) for x in samples]
    differences = values[:15]
    result = [Fraction(0)] * 15
    basis = [Fraction(1)]
    for n in range(15):
        for j, value in enumerate(basis):
            result[j] += differences[0] * value
        differences = [b - a for a, b in zip(differences, differences[1:])]
        next_basis = [Fraction(0)] * (len(basis) + 1)
        for j, value in enumerate(basis):
            next_basis[j] -= value * n / (n + 1)
            next_basis[j + 1] += value / (n + 1)
        basis = next_basis
    if any(poly(result, Fraction(n)) != value for n, value in enumerate(values)):
        raise ValueError("exported samples do not match the certified degree bound")
    return result


def residual(data, reverse, t, ratio):
    trace = poly(data["reverse_trace" if reverse else "plus_trace"], t)
    if reverse:
        product_sq = poly(data["reverse_product_sq"], t)
        return trace * trace * ratio * ratio - product_sq * (ratio * ratio + 1) ** 2
    product = poly(data["plus_product"], t)
    return trace * ratio - product * (ratio * ratio + 1)


def invert(data, reverse, ratio):
    """Exact rational sign bracket on the t>=1 hierarchy branch; no uniqueness claim."""
    lo, hi = Fraction(1), Fraction(4)
    if residual(data, reverse, lo, ratio) > 0:
        raise ValueError("target ratio is below the t>=1 branch endpoint")
    while residual(data, reverse, hi, ratio) < 0:
        hi *= 2
        if hi > 1024:
            raise ValueError("no sign bracket below t=1024")
    for _ in range(100):
        mid = (lo + hi) / 2
        if residual(data, reverse, mid, ratio) < 0:
            lo = mid
        else:
            hi = mid
    assert residual(data, reverse, lo, ratio) <= 0 <= residual(data, reverse, hi, ratio)
    return lo, hi


def masses(data, reverse, t):
    key = "reverse" if reverse else "plus"
    trace = poly([decimal(x) for x in data[key + "_trace"]], t)
    if reverse:
        product_sq = poly([decimal(x) for x in data["reverse_product_sq"]], t)
        product = product_sq.sqrt()
    else:
        product = poly([decimal(x) for x in data["plus_product"]], t)
        product_sq = product * product
    large = ((trace + (trace * trace - 4 * product_sq).sqrt()) / 2).sqrt()
    return product / large, large


def report(raw):
    data = dict(raw)
    for key in ("plus_trace", "plus_product", "reverse_trace", "reverse_product_sq"):
        data[key] = coefficients(data[key])
    refs = {k: fraction(raw[k]["value"]) for k in
            ("muon_ratio", "tau_ratio", "strange_mev", "bottom_mev", "charm_mev", "top_mev")}
    me = fraction(raw["electron_mev"])
    inputs = {"e (leptons)": (refs["muon_ratio"] * me, refs["tau_ratio"] * me),
              "d (down quarks)": (refs["strange_mev"], refs["bottom_mev"]),
              "u (up quarks)": (refs["charm_mev"], refs["top_mev"])}
    lines = ["# Implied flip ratios: frozen e8p inputs", "",
             "Inverse comparisons, not predictions. Each t is a rational sign bracket of the",
             "Lean-exported invariant equation on t >= 1. Brackets are narrower than 1e-28;",
             "the printed digits are numerical precision, not measurement precision.", "",
             "| Type | Third/second input | t (+) | t (reverse) | Input status |",
             "| --- | ---: | ---: | ---: | --- |"]
    uncertainty = {k: fraction(raw[k]["uncertainty"]) for k in refs}
    errors = {"e (leptons)": (uncertainty["muon_ratio"] * me, uncertainty["tau_ratio"] * me),
              "d (down quarks)": (uncertainty["strange_mev"], uncertainty["bottom_mev"]),
              "u (up quarks)": (uncertainty["charm_mev"], uncertainty["top_mev"])}
    fitted = {}
    sensitivities = []
    with localcontext() as ctx:
        ctx.prec = 70
        for name, (second, third) in inputs.items():
            ratio = third / second
            fits = []
            for reverse in (False, True):
                lo, hi = invert(data, reverse, ratio)
                t = decimal((lo + hi) / 2)
                small, large = masses(data, reverse, t)
                unit = small / (t * t)  # m2 / |delta|^2 for k=1
                fitted[name, reverse] = {"t": t, "unit": unit,
                    "delta_sq": decimal(second) / unit}
                fits.append(t)
            second_error, third_error = errors[name]
            ratio_lo = (third - third_error) / (second + second_error)
            ratio_hi = (third + third_error) / (second - second_error)
            endpoint_pairs = []
            for reverse in (False, True):
                lower = invert(data, reverse, ratio_lo)[0]
                upper = invert(data, reverse, ratio_hi)[1]
                endpoint_pairs.append(f"[{decimal(lower):.6f}, {decimal(upper):.6f}]")
            sensitivities.append(f"- {name}: + {endpoint_pairs[0]}; reverse {endpoint_pairs[1]}.")
            status = "precise charged-lepton ratios" if name.startswith("e") else "scheme/scale dependent"
            lines.append(f"| {name} | {decimal(ratio):.9f} | {fits[0]:.9f} | {fits[1]:.9f} | {status} |")
        lines += ["", "Input-endpoint root sensitivities (central ± each frozen uncertainty, treated",
                  "independently; these are not combined confidence intervals):", ""] + sensitivities
        lepton, down = fitted["e (leptons)", False], fitted["d (down quarks)", False]
        actual = decimal(inputs["e (leptons)"][0] / inputs["d (down quarks)"][0])
        expected = lepton["unit"] / down["unit"]
        predicted_mu = decimal(inputs["d (down quarks)"][0]) * expected
        lines += ["", "## Conditional shared-flip check (+ for leptons and down)", "",
                  f"Frozen m_mu = {decimal(inputs['e (leptons)'][0]):.9f} MeV; m_s = {decimal(inputs['d (down quarks)'][0]):.9f} MeV.",
                  f"Observed central m_mu/m_s = {actual:.9f}; shared-flip spectral ratio = {expected:.9f}.",
                  f"Calibrating the shared flip to m_s gives m_mu = {predicted_mu:.9f} MeV.",
                  f"The separately inferred |delta_e|/|delta_d| is {(lepton['delta_sq']/down['delta_sq']).sqrt():.9f}.",
                  "The frozen central values fail this shared-flip comparison. This is conditional on",
                  "the same first-order conversion/crossing normalization, not a scheme-independent exclusion.",
                  "", "## Separate up flip, down in + orientation", ""]
        for reverse in (False, True):
            up = fitted["u (up quarks)", reverse]
            ratio = (up["delta_sq"] / down["delta_sq"]).sqrt()
            lines.append(f"- Up {'reverse' if reverse else '+'}: |delta_u|/|delta_d| = {ratio:.9f}.")
    lines += ["", "These inferred flip ratios assume a common mass-unit and crossing normalization.",
              "With free type-dependent crossings or conversion factors the physical flip ratio is undetermined.",
              "nu: no measured third/second absolute-mass ratio is supplied by these frozen inputs; no t is inferred.",
              "", "## Reference and interpretation limits", "",
              "Leptons use the existing frozen muon/electron and tau/electron references",
              f"({raw['muon_ratio']['citation']}, {raw['tau_ratio']['citation']}).",
              "The tau reference limits lepton t precision; nine displayed decimals do not imply that accuracy.",
              "Quark inputs are the frozen PDG running-mass benchmarks: s at 2 GeV, c at m_c, b at m_b;",
              "the top entry is a direct-reconstruction benchmark. They are not all in one common scheme/scale.",
              "A common-scale running/matching calculation is required for a physical cross-sector test.",
              "[PDG 2024 quark conventions](https://pdg.lbl.gov/2024/tables/rpp2024-sum-quarks.pdf).",
              "Forward ratios also admit reciprocal t values, with the same delta-normalized spectrum",
              "(`LightSpectrum.reciprocal_normalized_invariants`); the table displays t >= 1.",
              "The reverse lepton solution may be below 2, outside the displayed asymptotic bounds.",
              "No experimental values, inferred t values or fitted rates are added to src.",
              "The first-order zero does not explain the measured first-generation mass."]
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean_log", type=Path, help="successful fast-check output from LightSpectrumInput.lean")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    log = args.lean_log.read_text()
    if "error:" in log or "== lean: FAILED" in log:
        parser.error("Lean export contains errors; refusing to report stale/partial input")
    rows = [line[len("LIGHT_SPECTRUM_INPUT "):] for line in log.splitlines()
            if line.startswith("LIGHT_SPECTRUM_INPUT ")]
    if len(rows) != 1:
        parser.error("expected exactly one LIGHT_SPECTRUM_INPUT export")
    raw = json.loads(rows[0])
    if raw.get("schema") != "pm.light-spectrum.inverse.v1" or raw.get("encoding") != "integer_samples_degree_le_14":
        parser.error("unsupported spectrum export schema")
    result = report(raw)
    if args.output:
        args.output.write_text(result)
    else:
        print(result, end="")


if __name__ == "__main__":
    main()
