import PMFermionConstants.Values
import E8PConstants.Format

/-!
# Tier Ladder comparison

Predictions are the canonical rows exported by `PMFermionConstants.Values` (`RowTemplate`, certified
enclosures). This file only renders them against reference values. Charged leptons are read on
shell (`PMFermionConstants.ReadoutScale`), so they compare with pole masses. Quark rows are not
derived yet and are not printed.

Reference: PDG 2024, S. Navas et al., Phys. Rev. D 110, 030001; tau mass PDG average 1776.93(9) MeV.
-/

namespace E8PConstants.TierLadderPredictions
open PMFermionConstants.Values

structure Measured where
  row : LeptonRow
  label : String
  massMeV : Rat
  sigmaMeV : Rat

private def fl (q : Rat) : Float := q.num.toFloat / Float.ofNat q.den
private def sq (x : Float) : Float := x * x

private def electronMeV : Rat := 0.51099895000
private def electronSigmaMeV : Rat := 0.00000000015
private def measurements : List Measured := [
  {row := .e, label := "e", massMeV := electronMeV, sigmaMeV := 0},
  {row := .mu, label := "mu", massMeV := 105.6583755, sigmaMeV := 0.0000023},
  {row := .tau, label := "tau", massMeV := 1776.93, sigmaMeV := 0.09}]

/-- Rendering only: predictions come from `Values.rowBounds`. -/
def render : List String := Id.run do
  let mut lines := ["Tier Ladder (charged leptons, on shell; electron units; prediction - reference)",
    "| row | prediction | reference | signed % | sigma |", "|---|---|---|---|---|"]
  for r in measurements do
    let b := rowBounds r.row
    let p := (fl b.1 + fl b.2) / 2
    let central := fl r.massMeV / fl electronMeV
    let err := Float.sqrt (sq (fl r.sigmaMeV / fl electronMeV) +
      sq (fl r.massMeV * fl electronSigmaMeV / sq (fl electronMeV)))
    let pct := (p - central) / central * 100
    let z := if r.row = .e then "n/a (unit)" else toString ((p - central) / err)
    lines := lines ++ ["| " ++ r.label ++ " | " ++ E8PConstants.ratDecimal ((b.1 + b.2) / 2) 8 ++ " | " ++
      toString central ++ " | " ++ toString pct ++ " | " ++ z ++ " |"]
  return lines

def report : IO Unit := do
  let out ← IO.getStdout
  for line in render do
    out.putStrLn line

end E8PConstants.TierLadderPredictions
