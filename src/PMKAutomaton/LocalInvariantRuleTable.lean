import PMKAutomaton.AutonomousRing

/-!
# Native finite rule table for the rational invariant audit

The bits are forward occupancy, backward occupancy, and marker, in that
order from least to most significant. Every table entry is kernel-checked
against AutonomousRing.explicitRule. The executable audit checks against
this same finite table. This adds no physical dynamics or readout.
-/
namespace PMKAutomaton.LocalInvariantRuleTable
open PMKAutomaton.AutonomousRing

def decode (i : Fin 8) : Site :=
  ((decide (i.val%2 = 1),decide (i.val/2%2 = 1)),decide (i.val/4 = 1))

def encode (s : Site) : ℕ :=
  (if s.1.1 then 1 else 0) + 2*(if s.1.2 then 1 else 0) + 4*(if s.2 then 1 else 0)

def expected : Fin 5 → Fin 2 → Fin 8 → ℕ :=
![
  ![![0,1,2,3,4,6,5,7],![0,1,2,7,4,6,5,3]],
  ![![0,5,6,3,4,1,2,7],![0,5,6,7,4,1,2,3]],
  ![![0,5,6,3,4,2,1,7],![0,5,6,7,4,2,1,3]],
  ![![0,6,5,3,4,1,2,7],![0,6,5,7,4,1,2,3]],
  ![![0,6,5,3,4,2,1,7],![0,6,5,7,4,2,1,3]]]

theorem table_matches_native : ∀ (k : Fin 5) (b : Bool) (i : Fin 8),
    encode (explicitRule k b (decode i)) = expected k (if b then 1 else 0) i := by decide +kernel

/-- Coordinate change relating kinds two and three, including both double variants. -/
def markerComplement (s : Site) : Site := (s.1,!s.2)

theorem two_three_conjugacy : ∀ (b : Bool) (s : Site),
    markerComplement (explicitRule 2 b (markerComplement s)) = explicitRule 3 b s := by decide +kernel

theorem complement_commutes_stream (n : ℕ) (s : State n) :
    (fun x => markerComplement (stream n s x)) =
      stream n (fun x => markerComplement (s x)) := rfl

end PMKAutomaton.LocalInvariantRuleTable
