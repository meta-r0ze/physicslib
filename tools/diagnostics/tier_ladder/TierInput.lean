import PMSubstrate.E8Values
import E8PConstants.Experimental
import Lean.Data.Json.Basic

/-! Geometry invariants and frozen comparison data. No inverse fit. -/
namespace E8PConstants.TierLadderInput
open Lean PMSubstrate.E8Values

def q (x : Rat) : Json := Json.str s!"{x.num}/{x.den}"
def model (k : Key) : Json := Json.mkObj [
 ("low",q (bounds k).1),("high",q (bounds k).2),("theorem",Json.str k.theoremName)]
def ref (k : Key) : Json := match expRef k with
 | none => Json.null
 | some r => Json.mkObj [("value",q r.value),("uncertainty",q r.uncertainty),("citation",Json.str r.citation)]
def row (name : String) (k : Key) (unit : String) : Json := Json.mkObj [
 ("particle",Json.str name),("model",model k),("reference",ref k),("unit",Json.str unit)]
def input : Json := Json.mkObj [
 ("schema",Json.str "pm.tier-ladder-comparison.v1"),
 ("period",toJson Delta),("directions",toJson sigma),("boundary",toJson chi),
 ("anchors",toJson D),("resolution",toJson RM),
 ("electron_mev",q (1000*(bounds .electronMassInput).1)),
 ("rows",Json.arr #[row "muon" .muonRatio "events",row "tau" .tauRatio "events",
 row "up" .upMeV "MeV",row "down" .downMeV "MeV",row "strange" .strangeMeV "MeV",
 row "charm" .charmMeV "MeV",row "bottom" .bottomMeV "MeV",row "top" .topMeV "MeV"])]
#eval IO.println ("TIER_LADDER_INPUT "++input.compress)
end E8PConstants.TierLadderInput
