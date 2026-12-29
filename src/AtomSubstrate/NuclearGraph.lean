import HadronSubstrate.Composite
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! # Typed links on a supplied graph

Complete graph examples count every unordered pair. No geometry or
coordination rule selects the graph of a physical nucleus here. -/
namespace AtomSubstrate
open HadronSubstrate

/-- Inter-nucleon link types. -/
inductive LinkType
  | pp | pn | nn
  deriving DecidableEq, Repr

/-- The type of a link between two labelled nucleons. -/
def edgeType : Nucleon → Nucleon → LinkType
  | .proton, .proton => .pp
  | .proton, .neutron => .pn
  | .neutron, .proton => .pn
  | .neutron, .neutron => .nn

/-- All edges of a vertex set (lower index first). -/
def cliqueEdges {n : Nat} (s : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (s.product s).filter (fun p => p.1 < p.2)

/-- Unordered pairs of `Fin n`, represented by the lower index first. -/
def pairEdges (n : Nat) : Finset (Fin n × Fin n) :=
  cliqueEdges Finset.univ

/-- Number of complete-graph edges of a given type for a labelling. -/
def completeEdgeCount {n : Nat} (label : Fin n → Nucleon) (t : LinkType) : Nat :=
  ((pairEdges n).filter (fun p => edgeType (label p.1) (label p.2) = t)).card

/-- H-3: one proton, two neutrons. -/
def h3Label : Fin 3 → Nucleon := fun i => if i = 0 then .proton else .neutron

/-- He-3: two protons, one neutron. -/
def he3Label : Fin 3 → Nucleon := fun i => if i = 0 then .neutron else .proton

/-- He-4: two protons, two neutrons. -/
def he4Label : Fin 4 → Nucleon := fun i => if (i : Nat) < 2 then .proton else .neutron

theorem h3_counts :
    completeEdgeCount h3Label .pp = 0 ∧
      completeEdgeCount h3Label .pn = 2 ∧
      completeEdgeCount h3Label .nn = 1 := by
  decide

theorem he3_counts :
    completeEdgeCount he3Label .pp = 1 ∧
      completeEdgeCount he3Label .pn = 2 ∧
      completeEdgeCount he3Label .nn = 0 := by
  decide

theorem he4_counts :
    completeEdgeCount he4Label .pp = 1 ∧
      completeEdgeCount he4Label .pn = 4 ∧
      completeEdgeCount he4Label .nn = 1 := by
  decide

/-- Deuterium: one proton, one neutron. -/
def dLabel : Fin 2 → Nucleon := fun i => if i = 0 then .proton else .neutron

theorem deuteron_counts :
    completeEdgeCount dLabel .pp = 0 ∧
      completeEdgeCount dLabel .pn = 1 ∧
      completeEdgeCount dLabel .nn = 0 := by
  decide

/-- Four fully linked parts have three neighbours each. -/
abbrev tetrahedron : SimpleGraph (Fin 4) := ⊤

theorem tetrahedron_neighbors (v : Fin 4) : tetrahedron.degree v = 3 := by
  fin_cases v <;> decide

end AtomSubstrate
