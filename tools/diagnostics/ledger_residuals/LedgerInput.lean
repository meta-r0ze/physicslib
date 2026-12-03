import E8PConstants.Experimental
import PMElementaryParticles.Values
import Lean.Data.Json.Basic

/-! Frozen comparison input only: certified e8p forward bounds, references and
unit calibration. No model is inferred or fitted, and this file is not in src. -/
namespace E8PConstants.LedgerResidualInput
open Lean

def qJSON (q : Rat) : Json := Json.str s!"{q.num}/{q.den}"

def interval (k : Key) : Json := Json.mkObj [
 ("low",qJSON (bounds k).1),("high",qJSON (bounds k).2),
 ("theorem",Json.str k.theoremName)]

def reference (k : Key) : Json := match expRef k with
 | none => Json.null
 | some r => Json.mkObj [("value",qJSON r.value),("uncertainty",qJSON r.uncertainty),
     ("citation",Json.str r.citation)]

def row (name : String) (k : Key) (unit : String) : Json := Json.mkObj [
 ("particle",Json.str name),("key",Json.str k.id),("unit",Json.str unit),
 ("model",interval k),("reference",reference k)]

def input : Json := Json.mkObj [
 ("schema",Json.str "pm.ledger-residual-targets.v1"),
 ("electron_mev",qJSON (1000*(bounds .electronMassInput).1)),
 ("toll",interval .toll),("margin",interval .margin),("alpha",interval .alpha),
 ("rows",Json.arr #[row "muon" .muonRatio "events",row "tau" .tauRatio "events",
  row "up" .upMeV "MeV",row "down" .downMeV "MeV",row "strange" .strangeMeV "MeV",
  row "charm" .charmMeV "MeV",row "bottom" .bottomMeV "MeV",row "top" .topMeV "MeV"])]

#eval IO.println ("LEDGER_RESIDUAL_INPUT "++input.compress)
end E8PConstants.LedgerResidualInput
