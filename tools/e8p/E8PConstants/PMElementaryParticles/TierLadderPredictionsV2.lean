import E8PConstants.PMElementaryParticles.TierLadderPredictions
import PMElementaryParticles.Values

/-!
# Tier Ladder v2 comparison, preserving the v1 record

Same registered PDG 2024 references, schemes, confidence/error conversion and
sign conventions as v1. The reference block is copied byte-for-byte from the
permanent v1 module because its concrete values are private. A verifier checks
that equality. No inverse fit. Model values/premises come only from Values.
Provenance: the boundary reassignment was noticed with the v1 muon miss in view;
its proposed mechanism justification is PM-3 System 5, not agreement with data.
This is not a blind prediction. v1 modules/output remain untouched. The v2
source/premise model is frozen before this report is run.
-/
namespace E8PConstants.TierLadderPredictionsV2
open E8PConstants.TierLadderPredictions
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


private def fl (q : Rat) : Float := q.num.toFloat / Float.ofNat q.den
private def sq (x : Float) : Float := x*x
private def fmt (x : Float) : String :=
 if 0<x.abs && x.abs<0.001 then toString (x*1000000) ++ "e-6" else toString x
private def rangeText (lo hi : Float) : String := "[" ++ fmt lo ++ ", " ++ fmt hi ++ "]"

private def cells (bounds : Rat × Rat) (r : Measured) : Array String := Id.run do
 let lo := fl bounds.1
 let hi := fl bounds.2
 let isElectron := decide (r.row = .e)
 let central := if isElectron then 1 else fl r.massMeV/fl electronMeV
 let unitErr := if isElectron then 0 else fl r.massMeV*fl electronSigmaMeV/sq (fl electronMeV)
 let sigLo := if isElectron then 0 else Float.sqrt (sq (fl r.minusMeV/fl electronMeV)+sq unitErr)
 let sigHi := if isElectron then 0 else Float.sqrt (sq (fl r.plusMeV/fl electronMeV)+sq unitErr)
 let factor : Float := if r.confidence90 then 1.6448536269514722 else 1
 let zLo := Float.sqrt (sq (fl r.minusMeV/fl electronMeV/factor)+sq unitErr)
 let zHi := Float.sqrt (sq (fl r.plusMeV/fl electronMeV/factor)+sq unitErr)
 let percent (p : Float) := (p-central)/central*100
 let z (p : Float) := (p-central)/(if p<central then zLo else zHi)
 let certificate := "[" ++ fixedDecimal (lowerScaled bounds.1 8) 8 ++ ", " ++
   fixedDecimal (upperScaled bounds.2 8) 8 ++ "]"
 let pred := if r.isInterval then certificate else
   ratDecimal ((bounds.1+bounds.2)/2) 10 ++ " (cert " ++ certificate ++ ")"
 let pct := if r.isInterval then rangeText (percent lo) (percent hi) else fmt (percent ((lo+hi)/2))
 let sigma := if isElectron then "n/a unit" else if r.isInterval then rangeText (z lo) (z hi) else fmt (z ((lo+hi)/2))
 let inside := if !r.isInterval then "point" else if lo≤central && central≤hi then "inside" else "outside"
 return #[pred,fmt central ++ " -" ++ fmt sigLo ++ "/+" ++ fmt sigHi,pct,sigma,inside]

def comparisonLines : List String := Id.run do
 let mut lines := ["Tier Ladder v2 — v1/v2 side by side; ratios in electron units",
   "Provenance: Error 1 was noticed with the v1 muon miss in view. Mechanism justification: PM-3 System 5 stabilizes the defect boundary. Not a blind prediction or a fit.",
   "Reference conventions unchanged: PDG 2024; leptons pole, s MS-bar 2 GeV, b MS-bar at mb plus quoted pole estimate, t direct/pole interpretation. Every quark row is scheme-dependent.",
   "Signed differences = prediction - reference. s/b MS-bar quoted errors are 90% CL: sigma pulls use Gaussian-equivalent errors /1.6448536269514722. Independent electron error propagation; no covariance model. Bottom pole is not independent.",
   "Enclosure rounding is not model uncertainty. V2 colour Protocol remains [0,pi], with the finite survival error. No endpoint is selected.",
   "", "| row | v1 prediction | v1 signed % | v1 sigma | v2 prediction | v2 signed % | v2 sigma | reference +/- quoted uncertainty | v2 interval | v2 change | scheme |",
   "|---|---|---|---|---|---|---|---|---|---|---|"]
 for r in measurements do
   let a := cells (PMElementaryParticles.Values.tierLadderBounds r.row) r
   let b := match PMElementaryParticles.Values.tierLadderBoundsV2 r.row with
    | none => #["v2 excluded","","n/a","n/a","excluded"]
    | some q => cells q r
   lines := lines ++ ["| " ++ String.intercalate " | " [r.label,a[0]!,a[2]!,a[3]!,b[0]!,b[2]!,b[3]!,a[1]!,b[4]!,PMElementaryParticles.Values.tierLadderChangesV2 r.row,r.scheme] ++ " |"]
 lines := lines ++ ["", "Not derived in either version: u,d (first-generation next-order mass); c (charm shift). Tau: v1 only; v2 leading term reopened.", "", "Per-row v1/v2 premise record:"]
 for r in measurements do
   lines := lines ++ [r.label ++ " v1: " ++ String.intercalate "; " (PMElementaryParticles.Values.tierLadderPremises r.row),
     r.label ++ " v2: " ++ String.intercalate "; " (PMElementaryParticles.Values.tierLadderPremisesV2 r.row)]
 return lines

def report : IO Unit := do
 let root := (← IO.appDir) / ".." / ".." / ".."
 let verification ← IO.Process.output {
   cmd := "python3"
   cwd := root.toString
   args := #["tools/e8p/verify_tier_ladder_v2.py"]
 }
 if verification.exitCode != 0 then throw (IO.userError verification.stderr)
 let out ← IO.getStdout
 out.putStr verification.stdout
 out.putStrLn "References: tools/e8p/TierLadderReferences.md (permanent v1 PDG 2024 reference record)."
 for line in comparisonLines do out.putStrLn line
end E8PConstants.TierLadderPredictionsV2
