#!/usr/bin/env python3
"""Import-graph audit for the proposed level x slot library grid.

Reads every Lean module under src/, extracts its imports, assigns a tentative
grid cell, and reports cell-level edges, cycles and move batches.  This is an
audit tool only: it does not edit src/ and does not build Lean.

Usage:
  python3 tools/library_grid_imports.py            # summary
  python3 tools/library_grid_imports.py --json     # machine-readable audit
  python3 tools/library_grid_imports.py --module-table
  python3 tools/library_grid_imports.py --cell-table
"""
from __future__ import annotations

import argparse
import collections
import json
import os
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"

# ---------------------------------------------------------------------------
# Tentative cells.
#
# Default is the cell proposed by the library mapping.  The sets below are the
# module-level exceptions justified in tools/library_grid_report.md.  Assignment
# is deliberately conservative: a module is only moved when its own docstring /
# declarations identify a different slot or level.
# ---------------------------------------------------------------------------

# E8Action: the Paper II library is mostly E8 action, but it also owns node wall,
# carrier, generation, reference-network and hadron-part constructions.
PMA_NODE_ACTION = set("""
AmplitudeTrace BranchGateBoundary BranchMixerSynthesis CarrierAdmittance CarrierFlip
CarrierGateCompletion CarrierRatio CarrierStatistics CertainTransferRate ChargedCurrent
ChiralityConvention ChiralLightBand ClassAdmission ClassBlindFlip CoherentComparisonRepair
ColourRegister ComparisonFactorization CompletedCarrierPhase CompositeSchur ConcreteFermion
ConcreteSpectrum ConfinedAxialCurrent ContactFierz ContactMatching ContactRunning
ControllerHamiltonian CrossingScale CyclicSeesaw CyclicSpectrum DetunedWire DetuningGap
Dirac DiracEnergy DistinctionEvents DomainWall DomainWallSpectrum Doubling EnergyCounts
Entanglement EvenComplement EvenRootPhase ExactZeroMode FermionFlip FlavorEvolution
FlavorWallReduction InertiaCertificate InertiaCongruence InertiaStability InterWallDiagonal
InvolutionComparison InvolutionSpectral KronReduction LabelInsertion LightLeakage
LightSpectrum MassiveVATrace Measurement NativeDetuning NativeExternal NativeWallOffset
NeutralCurrent NodeAmplitude NodeElimination OrderComparison OtherWallFlipEvent
OtherWallStationary PairedRootFlip ReferenceDetuning ReferenceLegSymmetry ReferenceNode
ReferenceNodeBoundary ReferenceRouting ReferenceSelection ReferenceWallFactorization
ReferenceWallRotation RelativisticPhase SectorBudget SelectiveCarrierRouting SignedSpectrum
SignFlip SpinorCompleteness SpinorEvenFrame SpinorVertex SplitClassBlindFlip TextureZero
TwoStreamDispersion VATrace WallChiralCurrent WallCoin WallCurrentWeights WallDispersion
WallEnergy WallExchange WallHopPhase WallImpedanceChoice WallImpedanceModel
WallLatticeSpectrum WallOffset WallRanks WallRest WallRestChirality WallSeesaw
WallSpectrumLink WallTransfer WeakVertex ZeroModeCoupling
""".split())
PMA_NODE_SUBSTRATE = set("""
GenerationEncoding GenerationHistory GenerationLabel GenerationOrientation GenerationParity
Generations GenerationSector GenerationWalls
""".split())
PMA_NODE_ACTION -= PMA_NODE_SUBSTRATE
PMA_HADRON_SUBSTRATE = set("ColourSinglet SingletJunction PairSpin".split())
PMA_HADRON_CONST = {"PairSubRecord"}
PMA_HADRON_ACTION = set("ConfinedCarrier ConfinedWalk".split())
PMA_NO_CELL = {"AppendixChecks"}

# ParticleSubstrate: Machine and the node law/action modules are Node action; the
# alignment modules are E8 action; the exported constants are Node constants.
KA_E8_ACTION = set("ClockAlignment AlignedSectors ClockEps ClockPlaneProjection".split())
KA_NODE_ACTION = set("""
BoundaryErasure ClockedRootTrials FlipReadPricing HandoffAdmittance JointSuccessorConstraints
LocalController MaximinRefresh NodeAction NodeBoundary NodeCarriers NodeInterface NodeLaws
NodeRecord OpenHandoff OpenReferenceFlow OddReferenceSource RecordSupply RefreshSchedule
RestReversal RestSchedule RestWorkload RingReceiver RootClockCalibration RootCollisionRoutes
SectorBudget SubstrateSchedule TwoSiteHandoff WallCrossing
""".split())
KA_NODE_CONST = set("""
CarrierRatio Components GenerationClock GenerationIndex Interface LineCount SectorCharge
SectorPillars SectorPillarsCPG SectorToll Values
""".split())

# ParticleAction: catalogue objects stay Node substrate; protocols, walks,
# records and readouts are Node action; units/ledgers and final-channel inventory
# are Node constants/transitions.
EP_NODE_CONST = set("""
SharedUnits PhysicalUnits TierLedger ChannelParticleLedger ChannelStatusLedger Values
CatalogueSelection
""".split())
EP_NODE_ACTION = set("""
ChargeProtocols ClockWalk ControlledGluedRegister CycleReadout ElectricChiralKick
ElectricCompanionBank ElectricCompanionSetup ElectricCoordinateDecoder ElectricDecoderBoundary
ElectricFourPortRecord ElectricHeavyRecord ElectricPrimitiveFlagCosts EventRequirements
FootprintNoGo GappedGluedCrossing GeneratorConstraintBoundary GluedExcursions
HeavyCrossingCost HeavyFlipControl HeavyFlipNativeBoundary HeavyFlipRecords IsolatedExcitation
IsolatedReceiverTrace NoGo ProtocolCaveats ProtocolDynamics ProtocolFlagCosts ProtocolInventory
ProtocolReadout RecordCoordinates RecordEncoding RecordPortIdentification RefreshMap ResonanceLift
ReversalEvents RingRates RingSurvivors RootCollisionCharge Routing SpacetimeProgram
SubstrateFinalStates SubstrateLedger TrialityWalk TypedModesBridge VacancyPreparation
VacancyProjection WalkCharge WalkCovariance WalkSpinTransport WireReferenceCost WireSchedule
""".split())
EP_NODE_TRANS = {"FinalChannels"}

# HadronSubstrate: the composite frame is substrate; mass/ledger/residual modules are
# constants; interface/execution/selection modules are action.
HADRON_CONST = set("""
ColemanGlashow CompositeMasses HadronForm HadronRest MagneticShare MesonLines MesonMasses
NucleonBase NucleonLedger SpinFlavorMasses Values
""".split())
HADRON_ACTION = set("""
ClosedHold EventPassages NucleonInterface Occupancy SpinFlip
""".split())
HADRON_SUBSTRATE = set("Composite Nucleon Particle ChannelClass".split())

# PMAtoms: the proposed split.  System/Values are facades; SystemTower spans the
# nucleus and atom; Invariants aliases E8 values; E8AtomValues is shared by the
# nucleus and atom ladders.
ATOMS_NUC_SUB = set("""
NuclearGraph NuclearFolding NuclearLine NuclearPacking3D NuclearTopology NuclearPacking
NuclearCoordination NuclearMass Nucleus NuclearOccupancy NuclearShells SingleParticle
NuclearRegime FissionAsymmetry
""".split())
ATOMS_NUC_ACT = set("""
LatticeGreen LatticeCharge LatticeCharge3 LatticeCharge3Energy NuclearSelection
NucleusInterface CollectiveRate PersistenceRate PersistenceSelection TransitionSelection
ClockHierarchy AlphaClockComparison CollectiveRegime
""".split())
ATOMS_NUC_CONST = set("""
AlphaPersistence AxisSplit CertifiedEnclosure E8AtomValues FissionFissility Invariants
IsospinLedger LinkModes LinkWeights NuclearBinding NuclearCharge NuclearDeformation
NuclearLedger NuclearRateUnit PersistenceComplex ShellGaps ShellSystem SystemTower
TwoLedger
""".split())
ATOMS_NUC_TRANS = set("""
AlphaConfiguration AlphaFinite AlphaHindrance BetaDecay CollectiveE8 CollectiveFinite
CollectiveWaveBridge DecayInstantiation FermiFunction FissionFinite FissionSurface
FissionYield FragmentOverlap ListCohorts NuclearDecay NuclearExitWaveBridge ProtocolCandidates
SpectralDecoherenceInstances SpectralMeasure SpectralWaveBridge
""".split())
ATOMS_AT_SUB = set("Shells ElectronCloud PeriodicTable".split())
ATOMS_AT_ACT = set("AtomInterface HydrogenInterface Aufbau HundRule".split())
ATOMS_AT_CONST = set("Hydrogen ShellMass".split())
ATOMS_AT_TRANS = {"Hyperfine"}
ATOMS_NO_CELL = {"CertifiedNumerics", "System", "Values"}
ATOMS_SPAN = {"SystemTower", "E8AtomValues", "Invariants", "System", "Values"}

LIB_PRIMARY = {
    "E8Substrate": "E8.Substrate",
    "E8Action": "E8.Action",
    "E8Constants": "E8.Constants",
    "ParticleSubstrate": "Node.Substrate",
    "ParticleAction": "Node.Substrate",
    "ParticleConstants": "Node.Constants",
    "ParticleTransitions": "Node.Transitions",
    "ParticleFlavor": "Node.Transitions",
    "HadronConstants": "Hadron.Constants",
    "HadronSubstrate": "Hadron.Substrate",
    "HadronTransitions": "Hadron.Transitions",
}
KA_ALLOWED = {"Node.Substrate", "Node.Action"}

CELL_ORDER = [
    "Generic",
    "E8.Substrate", "E8.Action", "E8.Constants",
    "Node.Substrate", "Node.Action", "Node.Constants", "Node.Transitions",
    "Hadron.Substrate", "Hadron.Action", "Hadron.Constants", "Hadron.Transitions",
    "Nucleus.Substrate", "Nucleus.Action", "Nucleus.Constants", "Nucleus.Transitions",
    "Atom.Substrate", "Atom.Action", "Atom.Constants", "Atom.Transitions",
    "Cosmo", "No cell", "Outside.root", "Outside.audit", "Vendored",
]
CELL_RANK = {c: i for i, c in enumerate(CELL_ORDER)}


def read_modules() -> tuple[dict[str, str], dict[str, list[str]]]:
    modules: dict[str, str] = {}
    imports: dict[str, list[str]] = {}
    for dirpath, dirnames, filenames in os.walk(SRC):
        for filename in sorted(filenames):
            if not filename.endswith(".lean"):
                continue
            path = Path(dirpath) / filename
            rel = path.relative_to(SRC)
            mod = str(rel.with_suffix("")).replace(os.sep, ".")
            modules[mod] = str(path)
            text = path.read_text(encoding="utf-8")
            imports[mod] = re.findall(r"^\s*import\s+([^\s]+)", text, re.M)
    return modules, imports


def current_lib(mod: str) -> str:
    return mod.split(".", 1)[0] if "." in mod else "ROOT"


def short(mod: str) -> str:
    return mod.split(".", 1)[1] if "." in mod else mod


def assign(mod: str) -> str:
    lib = current_lib(mod)
    s = short(mod)
    if lib == "ROOT":
        return "Outside.audit" if mod in {"AuditDependencies", "AuditStrict", "PMChecks"} else "Outside.root"
    if lib == "PersistenceMechanics":
        return "Generic"
    if lib == "PMCosmology":
        return "Cosmo"
    if lib == "classification":
        return "Vendored"
    if lib == "E8Substrate":
        return "E8.Substrate"
    if lib == "E8Action":
        if s in PMA_NO_CELL:
            return "No cell"
        if s in PMA_HADRON_SUBSTRATE:
            return "Hadron.Substrate"
        if s in PMA_HADRON_CONST:
            return "Hadron.Constants"
        if s in PMA_HADRON_ACTION:
            return "Hadron.Action"
        if s in PMA_NODE_SUBSTRATE:
            return "Node.Substrate"
        if s in PMA_NODE_ACTION:
            return "Node.Action"
        return "E8.Action"
    if lib == "E8Constants":
        return "E8.Constants"
    if lib == "ParticleSubstrate":
        if s in KA_E8_ACTION:
            return "E8.Action"
        if s in KA_NODE_ACTION or s.startswith("Machine."):
            return "Node.Action"
        if s in KA_NODE_CONST:
            return "Node.Constants"
        return "Node.Substrate"
    if lib == "ParticleAction":
        if s in EP_NODE_CONST:
            return "Node.Constants"
        if s in EP_NODE_ACTION:
            return "Node.Action"
        if s in EP_NODE_TRANS:
            return "Node.Transitions"
        return "Node.Substrate"
    if lib == "ParticleConstants":
        return "Node.Constants"
    if lib == "ParticleTransitions" or lib == "ParticleFlavor":
        return "Node.Transitions"
    if lib == "HadronConstants":
        return "Hadron.Constants"
    if lib == "HadronSubstrate":
        if s in HADRON_CONST:
            return "Hadron.Constants"
        if s in HADRON_ACTION:
            return "Hadron.Action"
        if s in HADRON_SUBSTRATE:
            return "Hadron.Substrate"
        return "Hadron.Substrate"
    if lib == "HadronTransitions":
        return "Hadron.Transitions"
    if lib == "PMAtoms":
        if s in ATOMS_NO_CELL:
            return "No cell"
        if s in ATOMS_NUC_SUB:
            return "Nucleus.Substrate"
        if s in ATOMS_NUC_ACT:
            return "Nucleus.Action"
        if s in ATOMS_NUC_CONST:
            return "Nucleus.Constants"
        if s in ATOMS_NUC_TRANS:
            return "Nucleus.Transitions"
        if s in ATOMS_AT_SUB:
            return "Atom.Substrate"
        if s in ATOMS_AT_ACT:
            return "Atom.Action"
        if s in ATOMS_AT_CONST:
            return "Atom.Constants"
        if s in ATOMS_AT_TRANS:
            return "Atom.Transitions"
        raise SystemExit(f"unassigned PMAtoms module: {mod}")
    raise SystemExit(f"unassigned module: {mod}")


def module_flags(mod: str, cell: str) -> list[str]:
    lib = current_lib(mod)
    s = short(mod)
    flags: list[str] = []
    if lib in LIB_PRIMARY:
        primary = LIB_PRIMARY[lib]
        if lib == "ParticleSubstrate":
            if cell not in KA_ALLOWED:
                flags.append("library-cell mismatch")
        elif cell != primary:
            flags.append("library-cell mismatch")
    if lib == "PMAtoms":
        if s in ATOMS_SPAN:
            flags.append("fits more than one cell")
        elif cell.startswith("E8."):
            flags.append("library split puts an E8 module in PMAtoms")
    if cell == "No cell":
        flags.append("matches no grid cell")
    return flags


def reason(mod: str, cell: str) -> str:
    """One-line reason: first docstring sentence, with a cell prefix."""
    text = Path(SRC / (mod.replace(".", "/") + ".lean")).read_text(encoding="utf-8") \
        if (SRC / (mod.replace(".", "/") + ".lean")).exists() else ""
    m = re.search(r"/-!(.*?)-/", text, re.S)
    doc = " ".join(m.group(1).split()) if m else ""
    doc = re.sub(r"^#+\s*", "", doc)
    doc = re.sub(r"\*\*", "", doc)
    if doc:
        # first sentence, bounded
        sentence = re.split(r"(?<=[.!?])\s+", doc, maxsplit=1)[0]
        if len(sentence) > 180:
            sentence = sentence[:177].rstrip() + "..."
        return sentence
    return f"{cell}: module role inferred from path and declarations; no module docstring."


def cell_edges(cells: dict[str, str], imports: dict[str, list[str]]) -> list[dict]:
    counts: collections.Counter = collections.Counter()
    examples: dict[tuple[str, str], list[tuple[str, str]]] = collections.defaultdict(list)
    for mod, deps in imports.items():
        for dep in deps:
            if dep not in cells:
                continue
            a, b = cells[mod], cells[dep]
            if a == b:
                continue
            counts[(a, b)] += 1
            if len(examples[(a, b)]) < 3:
                examples[(a, b)].append((mod, dep))
    out = []
    for (a, b), n in sorted(counts.items(), key=lambda kv: (CELL_RANK.get(kv[0][0], 999), CELL_RANK.get(kv[0][1], 999))):
        out.append({
            "from": a, "to": b, "count": n,
            "rank_ok": CELL_RANK.get(b, 999) <= CELL_RANK.get(a, 999),
            "examples": examples[(a, b)],
        })
    return out


def cell_sccs(cells: dict[str, str], edges: list[dict]) -> list[list[str]]:
    graph: dict[str, set[str]] = collections.defaultdict(set)
    nodes = set(cells.values())
    for e in edges:
        graph[e["from"]].add(e["to"])
    index: dict[str, int] = {}
    low: dict[str, int] = {}
    stack: list[str] = []
    onstack: set[str] = set()
    comps: list[list[str]] = []
    counter = 0

    def visit(v: str):
        nonlocal counter
        index[v] = low[v] = counter
        counter += 1
        stack.append(v)
        onstack.add(v)
        for w in graph.get(v, ()):
            if w not in index:
                visit(w)
                low[v] = min(low[v], low[w])
            elif w in onstack:
                low[v] = min(low[v], index[w])
        if low[v] == index[v]:
            comp = []
            while True:
                w = stack.pop()
                onstack.discard(w)
                comp.append(w)
                if w == v:
                    break
            comps.append(comp)

    for v in sorted(nodes):
        if v not in index:
            visit(v)
    return sorted([c for c in comps if len(c) > 1], key=len, reverse=True)


def move_batches(cells: dict[str, str], imports: dict[str, list[str]]) -> dict[str, list[str]]:
    """Modules that would change library under the proposed grid."""
    batches: dict[str, list[str]] = collections.defaultdict(list)
    for mod, cell in cells.items():
        lib = current_lib(mod)
        if lib == "PMAtoms":
            batches[cell].append(mod)
            continue
        if lib not in LIB_PRIMARY:
            continue
        primary = LIB_PRIMARY[lib]
        if lib == "ParticleSubstrate":
            if cell == "Node.Action" or cell == "Node.Constants" or cell == "E8.Action":
                batches[cell].append(mod)
        elif cell != primary:
            batches[cell].append(mod)
    return dict(sorted(batches.items(), key=lambda kv: CELL_RANK.get(kv[0], 999)))


def batch_edges(cells: dict[str, str], imports: dict[str, list[str]], batches: dict[str, list[str]]) -> dict[str, dict]:
    out: dict[str, dict] = {}
    for cell, members in batches.items():
        member_set = set(members)
        outgoing: collections.Counter = collections.Counter()
        incoming: collections.Counter = collections.Counter()
        out_examples: dict[str, list[tuple[str, str]]] = collections.defaultdict(list)
        in_examples: dict[str, list[tuple[str, str]]] = collections.defaultdict(list)
        for mod in members:
            for dep in imports.get(mod, ()):
                if dep in cells and cells[dep] != cell:
                    outgoing[cells[dep]] += 1
                    if len(out_examples[cells[dep]]) < 3:
                        out_examples[cells[dep]].append((mod, dep))
        for mod, deps in imports.items():
            if mod in member_set:
                continue
            for dep in deps:
                if dep in member_set:
                    incoming[cells[mod]] += 1
                    if len(in_examples[cells[mod]]) < 3:
                        in_examples[cells[mod]].append((mod, dep))
        out[cell] = {
            "modules": members,
            "outgoing": [{"to": k, "count": v, "examples": out_examples[k]} for k, v in
                         sorted(outgoing.items(), key=lambda kv: CELL_RANK.get(kv[0], 999))],
            "incoming": [{"from": k, "count": v, "examples": in_examples[k]} for k, v in
                         sorted(incoming.items(), key=lambda kv: CELL_RANK.get(kv[0], 999))],
        }
    return out


def build() -> dict:
    modules, imports = read_modules()
    cells = {m: assign(m) for m in modules}
    edges = cell_edges(cells, imports)
    sccs = cell_sccs(cells, edges)
    batches = move_batches(cells, imports)
    module_rows = []
    for mod in sorted(modules):
        cell = cells[mod]
        module_rows.append({
            "module": mod,
            "library": current_lib(mod),
            "cell": cell,
            "flags": module_flags(mod, cell),
            "reason": reason(mod, cell),
        })
    counts = collections.Counter(cells.values())
    return {
        "module_count": len(modules),
        "import_edge_count": sum(len(v) for v in imports.values()),
        "cells": dict(sorted(counts.items(), key=lambda kv: CELL_RANK.get(kv[0], 999))),
        "modules": module_rows,
        "cell_edges": edges,
        "cell_sccs": sccs,
        "move_batches": batch_edges(cells, imports, batches),
        "missing_cells": [c for c in CELL_ORDER if c not in counts and c not in
                          {"No cell", "Outside.root", "Outside.audit", "Vendored"}],
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--json", action="store_true", help="emit the full audit as JSON")
    ap.add_argument("--module-table", action="store_true", help="emit the module table as Markdown")
    ap.add_argument("--cell-table", action="store_true", help="emit the cell/edge summary as Markdown")
    args = ap.parse_args()
    data = build()
    if args.json:
        json.dump(data, sys.stdout, indent=2)
        return
    if args.module_table:
        print("| Module | Cell | Flag | Reason |")
        print("| --- | --- | --- | --- |")
        for row in data["modules"]:
            flag = "; ".join(row["flags"]) or "—"
            reason = row["reason"].replace("|", "\\|")
            print(f"| `{row['module']}` | `{row['cell']}` | {flag} | {reason} |")
        return
    if args.cell_table:
        print("| Cell | Modules |")
        print("| --- | ---: |")
        for cell, n in data["cells"].items():
            print(f"| `{cell}` | {n} |")
        print()
        print("| From | To | Edges | Earlier-rank target |")
        print("| --- | --- | ---: | --- |")
        for e in data["cell_edges"]:
            print(f"| `{e['from']}` | `{e['to']}` | {e['count']} | {'yes' if e['rank_ok'] else 'NO'} |")
        return
    print(f"modules: {data['module_count']}, direct src imports: {data['import_edge_count']}")
    print("cells:")
    for cell, n in data["cells"].items():
        print(f"  {n:4}  {cell}")
    print("cell cycles:")
    for comp in data["cell_sccs"]:
        print("  " + " <-> ".join(comp))
    print("move batches:")
    for cell, b in data["move_batches"].items():
        print(f"  {len(b['modules']):4}  {cell}")


if __name__ == "__main__":
    main()
