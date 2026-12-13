import ParticleSubstrate.Values
import E8PConstants.Experimental
import Lean.Data.Json.Basic

/-! Computable export of the proved one-type invariants through KA Values.
Measured inputs remain the frozen e8p references. This is an inverse comparison,
not a prediction or a mass-ledger replacement. -/
namespace E8PConstants.LightSpectrumComparison
open Lean ParticleSubstrate.Values

def ratJSON (q : Rat) : Json := Json.str s!"{q.num}/{q.den}"
def samples (f : ℚ→ℚ) : Json :=
 Json.arr ((List.range 20).map (fun i=>ratJSON (f (i:ℚ)))).toArray

def reference (k : Key) : Json := match expRef k with
 | none=>Json.null
 | some r=>Json.mkObj [("value",ratJSON r.value),("uncertainty",ratJSON r.uncertainty),
   ("citation",Json.str r.citation)]

def input : Json := Json.mkObj [
 ("schema",Json.str "pm.light-spectrum.inverse.v1"),
 ("encoding",Json.str "integer_samples_degree_le_14"),
 ("plus_trace",samples lightPlusTraceQ),
 ("plus_product",samples lightPlusProductQ),
 ("reverse_trace",samples lightReverseTraceQ),
 ("reverse_product_sq",samples lightReverseProductSqQ),
 ("electron_mev",ratJSON (1000*(bounds .electronMassInput).1)),
 ("muon_ratio",reference .muonRatio),("tau_ratio",reference .tauRatio),
 ("strange_mev",reference .strangeMeV),("bottom_mev",reference .bottomMeV),
 ("charm_mev",reference .charmMeV),("top_mev",reference .topMeV)]

#eval IO.println ("LIGHT_SPECTRUM_INPUT "++input.compress)
end E8PConstants.LightSpectrumComparison
