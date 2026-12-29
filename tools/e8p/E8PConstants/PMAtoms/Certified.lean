import PMAtoms.NuclearBinding
import Batteries.Data.Float.Rat
import PMAtoms.Values
import E8PConstants.Format
import E8PConstants.PMAtoms.Periodic

/-!
# Nuclear and atomic readouts

Everything printed here is read from `src/`; this module only formats and compares.

* **E8 nuclear mass** — `PMAtoms.certifiedMass` (`NuclearLedger`), the stable-line nuclear ledger.
  It is noncomputable (`π`, `A^(2/3)`, `√`); `PMAtoms.certifiedMass_bounds` proves the computable
  rational enclosure `[cmLo, cmHi]` used here. The enclosure is the exact value of the formula to
  the printed digits, **not** the model's accuracy.
* **Accuracy** — on the stable line the ledger matches measured masses to `5.0 m_e` rms
  (`≈ 0.0026 u`, `≈ 2.5 MeV`); the floor of the bulk terms is `≈ 3.3 m_e` (`PMAtoms/OVERVIEW.md` §Comparison).
  It is not a mass surface over `(Z, N)`: off the stable line it has no isospin restoring term
  (`PMAtoms.IsospinLedger`).
* **Regime** — `PMAtoms.Values.regimeOf`; `beyond` is past the `Z = 96, N = 152` frontier.
* **Residual** — `E8 − measured` (the sign used in `PMAtoms/OVERVIEW.md` §Comparison).
* **Measured** — frozen isotope masses (`Periodic`), comparison only.
* **Ground multiplicity** — `PMAtoms.Values.groundMultiplicity` (Hund's first rule, derived by
  counting, on the Aufbau configuration; the fill order is an input).
-/

namespace E8PConstants

open PMAtoms.Hund

/-- Observed ground-term multiplicities `2S+1`, `Z = 1–54` (comparison data). -/
def observedMultiplicity : List ℕ :=
  [2, 1, 2, 1, 2, 3, 4, 3, 2, 1,
   2, 1, 2, 3, 4, 3, 2, 1,
   2, 1, 2, 3, 4, 7, 6, 5, 4, 3, 2, 1, 2, 3, 4, 3, 2, 1,
   2, 1, 2, 3, 6, 7, 6, 5, 4, 1, 2, 1, 2, 3, 4, 3, 2, 1]

theorem observedMultiplicity_length : observedMultiplicity.length = 54 := by decide

/-- The mismatches are exactly Cr, Nb, Mo, Pd. -/
theorem aufbau_mismatches :
    ((List.range 54).filter fun i =>
        groundMultiplicity (i + 1) ≠ observedMultiplicity.getD i 0).map (· + 1) =
      [24, 41, 42, 46] := by
  decide +kernel

/-- **Hund on the observed configurations of the Aufbau exceptions** (open subshells only):
Cr `3d⁵4s¹` → 7, Nb `4d⁴5s¹` → 6, Mo `4d⁵5s¹` → 7, Pd `4d¹⁰` → 1; also Cu `3d¹⁰4s¹` → 2,
Ru `4d⁷5s¹` → 5, Rh `4d⁸5s¹` → 4, Ag `4d¹⁰5s¹` → 2. -/
theorem groundMultiplicity_exceptions :
    configSpin2 [((3, 2), 5), ((4, 0), 1)] + 1 = 7 ∧
    configSpin2 [((4, 2), 4), ((5, 0), 1)] + 1 = 6 ∧
    configSpin2 [((4, 2), 5), ((5, 0), 1)] + 1 = 7 ∧
    configSpin2 [((4, 2), 10)] + 1 = 1 ∧
    configSpin2 [((3, 2), 10), ((4, 0), 1)] + 1 = 2 ∧
    configSpin2 [((4, 2), 7), ((5, 0), 1)] + 1 = 5 ∧
    configSpin2 [((4, 2), 8), ((5, 0), 1)] + 1 = 4 ∧
    configSpin2 [((4, 2), 10), ((5, 0), 1)] + 1 = 2 := by
  decide +kernel

/-- Under the H-3 and He-3 pairwise equations, the He-4 pairwise prediction is
`b_H3 + b_He3 = 0.017392 u`, not the measured `0.030377 u`. -/
theorem he4_pairwise_shortfall (wpp wpn wnn : ℝ)
    (hH3 : 2 * wpn + wnn = 0.009106)
    (hHe3 : wpp + 2 * wpn = 0.008286) :
    wpp + 4 * wpn + wnn = 0.017392 ∧
      wpp + 4 * wpn + wnn < 0.030377 := by
  constructor <;> linarith

/-- The missing He-4 amount is the 4-body closure `≈0.012985 u`. -/
theorem he4_closure_gap (wpp wpn wnn : ℝ)
    (hH3 : 2 * wpn + wnn = 0.009106)
    (hHe3 : wpp + 2 * wpn = 0.008286) :
    0.030377 - (wpp + 4 * wpn + wnn) = 0.012985 := by
  linarith

/-- **Mirror relation.** `w_nn − w_pp` is exactly the H-3/He-3 mass displacement. -/
theorem mirror_link_difference (wpp wpn wnn : ℝ)
    (hH3 : 2 * wpn + wnn = 0.009106)
    (hHe3 : wpp + 2 * wpn = 0.008286) :
    wnn - wpp = 0.000820 := by
  linarith

open PMAtoms

/-- Where the enclosure is printed: `A > 4` (the mean-field ledger; `A ≤ 4` uses the line
counts) and inside the deformed frontier (`PMAtoms.Values.deformedFrontierB`). -/
def certifiedDomain (z n : Nat) : Bool := decide (4 < z + n) && PMAtoms.Values.deformedFrontierB z n

/-- Enclosure of `certifiedMass` in `m_e` (`PMAtoms.cmLo`, `cmHi` at 6 digits). -/
def certifiedME (z n : Nat) : Option (Rat × Rat) :=
  if certifiedDomain z n then some (PMAtoms.Values.cmLo z n 6, PMAtoms.Values.cmHi z n 6) else none

/-- The same enclosure in `u` (`m_e` in `u` is a unit input). -/
def certifiedU (z n : Nat) : Option (Rat × Rat) :=
  (certifiedME z n).map (fun p => (p.1 * electronMassU, p.2 * electronMassU))

def regimeStr (z n : Nat) : String :=
  match PMAtoms.Values.regimeOf z n with
  | .light => "light" | .mid => "mid"
  | .deformedActinide => "deformed" | .beyondFrontier => "beyond"

/-- Frozen measured isotope mass in `u` (comparison only). -/
def isoMass (z a : Nat) : Option Rat :=
  match findIsotopeMass z a with
  | some m => some m
  | none => (extendedIsotopeMassU.find? (fun ((z', a'), _) => z' = z ∧ a' = a)).map (fun (_, m) => m)

/-- `lo..hi` at `p` decimals. -/
def bracket (lo hi : Rat) (p : Nat) : String :=
  s!"{fixedDecimal (lowerScaled lo p) p}..{fixedDecimal (upperScaled hi p) p}"

/-- Signed fixed-point string. -/
def signed (q : Rat) (p : Nat) : String :=
  (if q ≥ 0 then "+" else "") ++ fixedDecimal (lowerScaled q p) p

def isoStr (z a : Nat) : String :=
  match isoMass z a with
  | some m => fixedDecimal (lowerScaled m 6) 6
  | none => "—"

/-- Residual `E8 − measured` in `u`, from the enclosure midpoint. -/
def residualU (z n : Nat) : Option Rat :=
  match certifiedU z n, isoMass z (z + n) with
  | some p, some m => some ((p.1 + p.2) / 2 - m)
  | _, _ => none

/-- Standard isotopes (`Z = 1..maxZ`) plus the extended comparison set. -/
def certifiedNuclei (maxZ : Nat) : List (Nat × Nat) :=
  ((List.range maxZ).map (fun i => (i + 1, standardMassNumber.getD i (2 * (i + 1)))))
    ++ extendedIsotopeMassU.map (fun ((z, a), _) => (z, a))

/-- Convert a rational to Float for the RMS display calculation. -/
def ratToFloat (q : Rat) : Float := Float.ofInt q.num / Float.ofNat q.den

/-- Residuals in `m_e` for the 26 stable-line nuclei with `12 ≤ A ≤ 208`. -/
def stableLineResidualsME : List Rat :=
  (certifiedNuclei 20).filterMap fun p =>
    if 12 ≤ p.2 ∧ p.2 ≤ 208 then
      (residualU p.1 (p.2 - p.1)).map (fun r => r / electronMassU)
    else none

/-- Mean of the stable-line residuals. -/
def stableLineMeanME : Float :=
  let xs := (stableLineResidualsME.map ratToFloat)
  if xs = [] then 0 else xs.sum / Float.ofNat xs.length

/-- RMS about the mean of the 26 stable-line residuals. -/
def stableLineRmsAboutMeanME : Float :=
  let xs := (stableLineResidualsME.map ratToFloat)
  let m := stableLineMeanME
  if xs = [] then 0 else
    Float.sqrt ((xs.map (fun x => (x - m) ^ 2)).sum / Float.ofNat xs.length)

/-- Stable-line scatter of the ledger, rounded to `5.0 m_e` about the mean of
the 26 frozen nuclei with `12 ≤ A ≤ 208` (`PMAtoms/OVERVIEW.md` §Comparison). -/
def ledgerScatterME : Rat :=
  let tenths := Float.round (stableLineRmsAboutMeanME * 10)
  (tenths / 10).toRat?.getD 5

/-- Residual in units of the ledger's stable-line scatter (a model z-score, not an experimental
σ: measured masses are known to `~10⁻⁹ u`, so the comparison scale is the model's own scatter). -/
def scatterZ (z n : Nat) : Option Rat :=
  (residualU z n).map (fun r => r / electronMassU / ledgerScatterME)

def absQ (q : Rat) : Rat := if q ≥ 0 then q else -q

/-- `✓` within 1 scatter, `~` within 2, `!` beyond (as in `--audit`). -/
def zGlyph (q : Rat) : String :=
  if absQ q ≤ 1 then "✓" else if absQ q ≤ 2 then "~" else "!"

def zStr (z n : Nat) : String :=
  match scatterZ z n with
  | some q => s!"{signed q 2} {zGlyph q}"
  | none => "—"

def certifiedRow (z a : Nat) : String :=
  let n := a - z
  let meStr := match certifiedME z n with
    | some p => bracket p.1 p.2 4
    | none => "—"
  let uStr := match certifiedU z n with
    | some p => bracket p.1 p.2 6
    | none => "—"
  let (rU, rME) := match residualU z n with
    | some r => (signed r 6, signed (r / electronMassU) 2)
    | none => ("—", "—")
  s!"{z}  {symbol z}  {a}  {n}  {meStr}  {uStr}  {isoStr z a}  {rU}  {rME}  {zStr z n}  {regimeStr z n}"

def ledgerBasis : String :=
  "Basis for all mass rows: PMAtoms.certifiedMass (packing and paired shell ledger), with data-selected p/n binding (CompositeTemplate.proposed). Inputs: mₑ=0.000548579909065 u (SIUnits), scatter=5 mₑ (stable-line RMS, score only)."

def certifiedTable (maxZ : Nat) : List String :=
  let header :=
    "Z  Sym  A   N   E8 ledger (m_e)          E8 ledger (u)         measured(u)  E8−meas(u)  E8−meas(m_e)  z(scatter)  regime"
  let nuclei := certifiedNuclei maxZ
  let zs := nuclei.filterMap (fun p => scatterZ p.1 (p.2 - p.1))
  let within (t : Rat) := (zs.filter (fun q => absQ q ≤ t)).length
  let summary :=
    s!"{zs.length} nuclei compared:  |z| ≤ 1: {within 1}   |z| ≤ 2: {within 2}   |z| ≤ 3: {within 3}"
  let notes := [
    ledgerBasis,
    "E8 ledger = PMAtoms.certifiedMass (stable-line nuclear ledger), printed as its proved rational",
    "  enclosure: the formula's exact value to these digits, not its accuracy.",
    "z(scatter) = (E8 − measured) / 5.0 m_e, the ledger's rms scatter on the stable line",
    "  (≈ 0.0026 u, ≈ 2.5 MeV). A model z-score, not an experimental σ. ✓ |z|≤1, ~ |z|≤2, ! >2.",
    "measured = frozen isotope mass (comparison only). E8−meas uses the enclosure midpoint.",
    "regime = PMAtoms.regimeOf; — = outside the printed domain (A ≤ 4 or past the Z=96, N=152 frontier)." ]
  (header :: nuclei.map (fun p => certifiedRow p.1 p.2)) ++ ("" :: summary :: "" :: notes)

/-- One nucleus, with what each line is. -/
def certifiedNuclide (z n : Nat) : List String :=
  let a := z + n
  match certifiedME z n, certifiedU z n with
  | some p, some q =>
      let head := [
        s!"{symbol z}-{a}  Z={z} N={n}  regime={regimeStr z n}",
        ledgerBasis,
        "  E8 ledger mass  (PMAtoms.certifiedMass, stable-line nuclear ledger; exact rational enclosure)",
        s!"    m_e   {bracket p.1 p.2 4}",
        s!"    u     {bracket q.1 q.2 6}" ]
      let cmp := match residualU z n with
        | some r =>
          let rME := r / electronMassU
          [ s!"  measured (frozen isotope mass)   {isoStr z a} u",
            s!"  E8 − measured                    {signed r 6} u  =  {signed rME 2} m_e  =  {signed (rME * electronMassMeV) 3} MeV",
            s!"  ledger scatter (stable line)     ±{fixedDecimal (lowerScaled (ledgerScatterME * electronMassU) 4) 4} u rms  (5.0 m_e)",
            s!"  z (residual / scatter)           {signed (rME / ledgerScatterME) 2} {zGlyph (rME / ledgerScatterME)}" ]
        | none => [ "  measured: no frozen isotope mass for this nucleus" ]
      head ++ cmp ++
        [ "  note: the enclosure is the formula's exact value, not its accuracy; residuals inside the",
          "        scatter are not signals. certifiedMass has no isospin restoring term, so nuclei far",
          "        from the stable line are outside what it describes (PMAtoms.IsospinLedger)." ]
  | _, _ =>
      [ s!"{symbol z}-{a}  Z={z} N={n}  regime={regimeStr z n}",
        "  no enclosure printed: A ≤ 4 (line-count regime) or past the Z=96, N=152 frontier" ]

/-! ## Periodic table -/

/-- `2S+1` from Hund's rule, with the observed term when it differs (`Z ≤ 54`). -/
def multiplicityStr (z : Nat) : String :=
  let g := PMAtoms.Values.groundMultiplicity z
  match observedMultiplicity[z - 1]? with
  | some o => if o == g then toString g else s!"{g}≠{o}"
  | none => toString g

/-- `(matches, compared)` of Hund `2S+1` against the observed terms for `Z = 1..maxZ`. -/
def multiplicityScore (maxZ : Nat) : Nat × Nat :=
  let zs := (List.range maxZ).map (· + 1)
  let cmp := zs.filterMap fun z =>
    (observedMultiplicity[z - 1]?).map (· == PMAtoms.Values.groundMultiplicity z)
  (cmp.count true, cmp.length)

def periodicTable (maxZ : Nat) : List String :=
  let header :=
    "Z   Sym  configuration                  K  L  M  N  2S+1  A   E8 ledger(u)  measured(u)  E8−meas(m_e)  z(scatter)  cloud(eV)  regime"
  let rows := (List.range maxZ).map (fun i =>
    let z := i + 1
    let a := standardMassNumber.getD i (2 * z)
    let n := a - z
    let e8 := match certifiedU z n with
      | some p => fixedDecimal (lowerScaled ((p.1 + p.2) / 2) 6) 6
      | none => "—"
    let res := match residualU z n with
      | some r => signed (r / electronMassU) 2
      | none => "—"
    let shells := String.intercalate "  " ((shellCounts z).map toString)
    s!"{z}  {symbol z}  {configuration z}  |  {shells}  {multiplicityStr z}  {a}  {e8}  {isoStr z a}  {res}  {zStr z n}  {fixedDecimal (lowerScaled (cloudEnergyRat z) 2) 2}  {regimeStr z n}")
  let notes := [
    "configuration = PMAtoms.Aufbau.configuration: capacities 2(2ℓ+1) proved (AtomSubstrate.Shells); the fill order is a supplied input.",
    s!"2S+1 = PMAtoms.Hund.groundMultiplicity: Hund's first rule derived by counting same-spin pairs (PMAtoms.HundRule); g≠o marks an observed term o that differs; {(multiplicityScore maxZ).1} of {(multiplicityScore maxZ).2} match (misses are Aufbau configuration exceptions).",
    ledgerBasis ++ " Masses use enclosure midpoints (— for A ≤ 4).",
    "cloud = hydrogenic electron binding Σ −R∞/n² (PMAtoms.ElectronCloud, certified R∞), no screening.",
    "measured = frozen isotope mass (comparison only)." ]
  (header :: rows) ++ ("" :: notes)

theorem periodicTable_length (maxZ : Nat) : (periodicTable maxZ).length = maxZ + 7 := by
  simp [periodicTable]

end E8PConstants
