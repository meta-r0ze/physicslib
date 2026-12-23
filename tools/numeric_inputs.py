"""Audit decimal inputs of Lean definitions. Run with --list for the source ledger.

Integer lattice counts and proof targets are not measurements. Also inventory
non-decimal unit constants and explicit model assignments that a decimal scan
cannot find. Assigned integer choices are flagged separately when data selection is unknown.
"""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1] / "src"
records = {}


def register(module, names, category, source):
    if category not in {"unit", "published maths", "script output", "measured", "chosen using data", "assigned"} or not source.strip():
        raise ValueError((category, source))
    for name in names.split():
        key = module + "." + name
        if key in records:
            raise ValueError(key)
        records[key] = (category, source)


register("E8Substrate/Readouts", "speedOfLight", "unit", "SI exact c in 10^7 m/s")
register("E8Substrate/SIUnits", "electronMassMeVRat electronMassU", "unit", "CODATA 2022")
register("E8Substrate/SIUnits", "cFmPerSecondRat hbarcMeVFmRat", "unit", "SI definitions of c, h and e")
register("ParticleTransitions/MuonDecay", "twoLoop", "published maths", "van Ritbergen–Stuart, hep-ph/9812323 (9)")
register("ParticleTransitions/MuonDecay", "electronMassTwoLoop tauLoopTwoLoop threeLoop muonLoopThreeLoop",
         "published maths", "arXiv:2607.02657 (9–10) and accompanying closed-loop terms")
register("ParticleTransitions/MuonDecay", "hadronicTwoLoop_lo hadronicTwoLoop_hi hadronicThreeLoop_lo hadronicThreeLoop_hi",
         "chosen using data", "Hadronic allowances from arXiv:2607.02657 (13–16), outside central series")
register("HadronConstants/StrongDressing", "fopt2 fopt3 fopt4", "published maths", "Baikov et al., PRL 101 012002")
register("HadronConstants/StrongDressing", "c5Estimate", "published maths", "Beneke–Jamin, JHEP 0809:044 estimate")
register("HadronConstants/StrongDressing", "sEW_lo sEW_hi asMtau_lo asMtau_hi",
         "script output", "StrongDressing running windows, tools/strong_running_check.py")
register("HadronTransitions/TauHadronic", "msMtau_lo msMtau_hi msMtau msOverMtauSq msOverMtauSq_lo msOverMtauSq_hi alphaStrongMid sEWMtau",
         "script output", "tools/strong_running_check.py and TauHadronic midpoint convention")
register("HadronTransitions/TauHadronic", "strangeFopt1 strangeFopt2", "published maths", "hep-ph/0412350 (12)")
register("HadronTransitions/TauHadronic", "deltaNPMid", "chosen using data", "Assigned midpoint of allowance scaled using arXiv:1312.1501")
register("HadronTransitions/PionCloud", "sigmaZ", "script output", "tools/confined_carrier.py")
register("HadronTransitions/PionCloud", "jNN jND jDD", "script output", "tools/carrier_pion_cloud.py")
register("HadronTransitions/ChargedCurrentRate", "deltaPi deltaK", "published maths", "Supplied radiative calculations, arXiv:1509.02220")
register("HadronTransitions/NeutronContinuum", "deltaRV", "published maths", "Supplied inner correction, arXiv:1807.10197")
register("HadronTransitions/NeutronContinuum", "neutronRadiativeIntegral", "script output", "tools/neutron_rc_certificate.py")
register("HadronConstants/CompositeTemplate", "proposed", "chosen using data", "Nucleon (legs, divisor) = (5,2), (3,1), CompositeMassPulls")
register("HadronTransitions/KaonWidth", "kaonDecayConstantE8", "assigned", "Assigned 1593 = Δ²−ν², EmissionSpace alternatives")
register("PMCosmology/Background", "z_eq_bounds", "assigned", "Assigned 1075π, Background equality proposal")

register("HadronTransitions/NeutronPrediction", "neutronCutoff neutronCube", "assigned", "Assigned finite diagnostic, side 3 and cutoff 253/100")
register("HadronTransitions/MesonFiniteChannels", "mesonFiniteCube", "assigned", "Assigned finite diagnostic, side 3")

# Certified endpoint constants. None is an input to the model.
certificates = {"ParticleTransfer/PMNSIntervals.lower", "ParticleTransfer/PMNSIntervals.upper",
                "ParticleConstants/RowTemplate.rowBounds"}
register("PMAtoms/CertifiedEnclosure", "cmLo cmHi", "published maths", "Rational bounds on π, Mathlib Real.pi_gt_d20 / pi_lt_d20")
decimal = re.compile(r"(?<![\w.])-?(?:\d+\.\d+(?:[eE][+-]?\d+)?|\d+[eE][+-]?\d+)(?!\w)")
decl = re.compile(r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable|unsafe|partial|local)\s+)*(?:def|abbrev)\s+([\w'.]+)")
comment = re.compile(r'/-|-/' + r'|--[^\n]*|"(?:\\.|[^"\\])*"')


def code(text):
    """Mask nested Lean comments and strings without joining adjacent tokens."""
    depth = start = 0
    result = []
    nested = re.compile(r"/-|-/")
    pos = 0
    while m := (nested if depth else comment).search(text, pos):
        pos = m.end()
        if not depth:
            result.append(text[start:m.start()])
        if m[0] == "/-":
            depth += 1
        elif depth:
            depth -= 1
        if not depth:
            start = pos
            result.append(" ")
    result.append(text[start:])
    return "".join(result)


def definitions(text):
    text = code(text)
    for m in decl.finditer(text):
        body = re.split(r"\n(?=[^\s|0-9(\-])", text[m.end():], maxsplit=1)[0]
        yield m[1], decimal.findall(body)


def main():
    errors = []
    seen = {}
    for path in sorted(ROOT.rglob("*.lean")):
        module = path.relative_to(ROOT).with_suffix("").as_posix()
        for name, numbers in definitions(path.read_text()):
            key = module + "." + name
            seen[key] = numbers
            if numbers and key not in records and key not in certificates:
                errors.append(f"{key} {numbers[:4]} needs class and source in tools/numeric_inputs.py")
    for key, (kind, source) in sorted(records.items()):
        if kind == "measured":
            errors.append(f"{key} move measured value to tools/e8p")
        if key not in seen and not key.endswith(".z_eq_bounds"):
            errors.append(f"stale input entry {key}")
        if "--list" in sys.argv:
            print(f"{key} | {kind} | {source} | {seen.get(key, [])}")
    if errors:
        sys.exit("\n".join(errors))
    print(f"Numeric input check passed ({len(records)} classified entries)")


if __name__ == "__main__":
    main()
