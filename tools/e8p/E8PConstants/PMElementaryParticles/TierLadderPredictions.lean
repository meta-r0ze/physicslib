import PMElementaryParticles.Values
import E8PConstants.Format

/-!
# Pre-registered official Tier Ladder comparison (written before evaluation)

Reference edition: PDG 2024 Review of Particle Physics, standard particle
listings. Electron-unit conversion uses the electron mass quoted by that
edition. Leptons use pole masses; strange uses MS-bar at 2 GeV; bottom uses
MS-bar at its own mass, with the quoted bottom pole estimate printed as an
additional scheme. Top uses the direct reconstructed mass with its pole
interpretation stated. EVERY quark row is flagged scheme-dependent.
Up, down and charm are NOT DERIVED, and receive no prediction comparison.

For intervals, compare both endpoints with the quoted experimental central
value. Signed percent and sigma use prediction minus measurement; for an
asymmetric experimental error use the error on that side. Electron-unit
uncertainties propagate numerator and electron errors in quadrature, except
the defining electron/electron ratio, which is exactly one. A quoted interval
is classified inside/outside by central-value inclusion. Rational enclosure
rounding is not a statistical model uncertainty. No fit or aggregate score.

The canonical source model and all its premises will be hash-frozen before
reference values are loaded and this report is run. No src/ value or premise
may change after the official comparison. This report is explicit-opt-in;
normal e8p reports do not execute it. Reference citations, the freeze manifest
and the final report accompany e8p_output.txt. No measured data enter src/.
-/

namespace E8PConstants.TierLadderPredictions
open PMElementaryParticles.BoundaryClosures

structure Measured where
 row : IncludedRow
 label : String
 scheme : String
 massMeV : Rat
 minusMeV : Rat
 plusMeV : Rat
 isInterval : Bool
 confidence90 : Bool := false

private def fl (q : Rat) : Float := q.num.toFloat / Float.ofNat q.den
private def sq (x : Float) : Float := x*x
private def fmt (x : Float) : String :=
 if 0<x.abs && x.abs<0.001 then toString (x*1000000) ++ "e-6" else toString x

private def rangeText (lo hi : Float) : String := "[" ++ fmt lo ++ ", " ++ fmt hi ++ "]"

/-- Rendering only. All predictions come from the canonical Values API;
measurement inputs are supplied by the pre-registered reference block below. -/
def render (electronMeV electronSigmaMeV : Rat) (rows : List Measured) : List String := Id.run do
 let mut lines := ["Official Tier Ladder comparison — frozen conditional model; PDG 2024 convention",
   "Predictions: electron units. Signed differences = prediction - reference.",
   "Certificate rounding is not statistical model uncertainty. All quark rows are scheme-dependent.",
   "s and b MS-bar errors are quoted 90% CL; their sigma column uses Gaussian-equivalent sigma = quoted half-width / 1.6448536269514722 (a reporting assumption).",
   "Electron errors are propagated independently; no covariance matrix is supplied. Bottom pole is a converted scheme estimate, not an independent observation.",
   "Intervals: colour Protocol plus the certified finite-retention error. No interpretation or aggregate score.",
   "", "| row | prediction | reference ± uncertainty (electron units) | signed % difference | difference / measurement sigma | central inside interval? | scheme |",
   "|---|---|---|---|---|---|---|"]
 for r in rows do
   let bounds := PMElementaryParticles.Values.tierLadderBounds r.row
   let lo := fl bounds.1
   let hi := fl bounds.2
   let isElectron := decide (r.row = .e)
   let central := if isElectron then 1 else fl r.massMeV/fl electronMeV
   let unitErr := if isElectron then 0 else fl r.massMeV*fl electronSigmaMeV/sq (fl electronMeV)
   let sigLo := if isElectron then 0 else Float.sqrt (sq (fl r.minusMeV/fl electronMeV)+sq unitErr)
   let sigHi := if isElectron then 0 else Float.sqrt (sq (fl r.plusMeV/fl electronMeV)+sq unitErr)
   let percent (p : Float) := (p-central)/central*100
   let sigmaScale : Float := if r.confidence90 then 1.6448536269514722 else 1
   let zLo := Float.sqrt (sq (fl r.minusMeV/fl electronMeV/sigmaScale)+sq unitErr)
   let zHi := Float.sqrt (sq (fl r.plusMeV/fl electronMeV/sigmaScale)+sq unitErr)
   let z (p : Float) := (p-central)/(if p<central then zLo else zHi)
   let certificate := "[" ++ E8PConstants.ratDecimal bounds.1 8 ++ ", " ++ E8PConstants.ratDecimal bounds.2 8 ++ "]"
   let pred := if r.isInterval then certificate else
     E8PConstants.ratDecimal ((bounds.1+bounds.2)/2) 10 ++ " (certificate " ++ certificate ++ ")"
   let pct := if r.isInterval then rangeText (percent lo) (percent hi) else fmt (percent ((lo+hi)/2))
   let sigma := if isElectron then "n/a (defining unit)" else if r.isInterval then rangeText (z lo) (z hi) else fmt (z ((lo+hi)/2))
   let inside := if !r.isInterval then "n/a (point)" else if lo≤central && central≤hi then "inside" else "outside"
   lines := lines ++ ["| " ++ r.label ++ " | " ++ pred ++ " | " ++ fmt central ++ " -" ++ fmt sigLo ++ "/+" ++ fmt sigHi ++ " | " ++ pct ++ " | " ++ sigma ++ " | " ++ inside ++ " | " ++ r.scheme ++ " |"]
 lines := lines ++ ["", "Not derived: u and d (first-order Economy kernel; next-order mass open); c (charm shift open).", "", "Per-row locked premises:"]
 for r in rows do
   lines := lines ++ [r.label ++ ": " ++ String.intercalate "; " (PMElementaryParticles.Values.tierLadderPremises r.row)]
 return lines

-- Reference data and the report entry point are appended only AFTER src/ is frozen.
end E8PConstants.TierLadderPredictions


namespace E8PConstants.TierLadderPredictions

/- Reference block loaded AFTER the source freeze, BEFORE the first report.
PDG 2024 summary tables and b-quark listing, cited in TierLadderReferences.md.
The 90%-CL to Gaussian-equivalent sigma convention is fixed before evaluation.
The pole estimate is the listing's stated two-loop conversion of its older
4.18 MS-bar input, not a new conversion of the 4.183 summary average. -/
private def electronMeV : Rat := 0.51099895000
private def electronSigmaMeV : Rat := 0.00000000015
private def measurements : List Measured := [
 {row := .e, label := "e", scheme := "pole; defining unit", massMeV := electronMeV,
  minusMeV := electronSigmaMeV, plusMeV := electronSigmaMeV, isInterval := false},
 {row := .mu, label := "mu", scheme := "pole", massMeV := 105.6583755,
  minusMeV := 0.0000023, plusMeV := 0.0000023, isInterval := false},
 {row := .tau, label := "tau", scheme := "pole", massMeV := 1776.93,
  minusMeV := 0.09, plusMeV := 0.09, isInterval := false},
 {row := .strange, label := "s", scheme := "MS-bar 2 GeV; scheme-dependent; quoted 90% CL", massMeV := 93.5,
  minusMeV := 0.8, plusMeV := 0.8, isInterval := true, confidence90 := true},
 {row := .bottom, label := "b MS-bar", scheme := "MS-bar at mb; scheme-dependent; quoted 90% CL", massMeV := 4183,
  minusMeV := 7, plusMeV := 7, isInterval := true, confidence90 := true},
 {row := .bottom, label := "b pole", scheme := "two-loop pole estimate; scheme-dependent; not independent", massMeV := 4780,
  minusMeV := 60, plusMeV := 60, isInterval := true},
 {row := .top, label := "t", scheme := "direct reconstruction; pole interpretation; scheme-dependent", massMeV := 172570,
  minusMeV := 290, plusMeV := 290, isInterval := false}]

/-- The only official comparison entry point; rejects drift of frozen sources. -/
def report : IO Unit := do
 let root := (← IO.appDir) / ".." / ".." / ".."
 let verification ← IO.Process.output {
   cmd := "python3"
   cwd := root.toString
   args := #["tools/e8p/verify_tier_ladder_freeze.py"]
 }
 if verification.exitCode != 0 then
   throw (IO.userError verification.stderr)
 let out ← IO.getStdout
 out.putStr verification.stdout
 out.putStrLn "References: PDG 2024, S. Navas et al., Phys. Rev. D 110, 030001."
 out.putStrLn "Leptons: https://pdg.lbl.gov/2024/tables/rpp2024-sum-leptons.pdf"
 out.putStrLn "Quarks: https://pdg.lbl.gov/2024/tables/rpp2024-sum-quarks.pdf"
 out.putStrLn "Bottom pole estimate: https://pdg.lbl.gov/2024/listings/rpp2024-list-b-quark.pdf"
 for line in render electronMeV electronSigmaMeV measurements do
   out.putStrLn line

end E8PConstants.TierLadderPredictions
