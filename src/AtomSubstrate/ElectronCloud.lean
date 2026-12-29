import AtomSubstrate.Nucleus

/-! # Electron occupancy and charge -/
namespace AtomSubstrate
/-- A spin-orbital: principal `n`, orbital `l`, magnetic `m`, spin up/down. -/
structure SpinOrbital where
  n : Nat
  l : Nat
  m : Int
  spin : Bool
  deriving DecidableEq, Repr

/-- The cloud state: a set of occupied spin-orbitals (Pauli by construction). -/
abbrev Cloud := Finset SpinOrbital

namespace Cloud

def electrons (C : Cloud) : Nat := C.card

def charge (C : Cloud) : Int := -(C.card : Int)

end Cloud

/-- The combined atom: nucleus (colour/baryon sector) + electron cloud
(lepton/charge sector). -/
structure AtomSystem where
  nucleus : Nuclide
  cloud : Cloud

namespace AtomSystem

def electrons (a : AtomSystem) : Nat := a.cloud.electrons

def toAtom (a : AtomSystem) : Atom := ⟨a.nucleus, a.electrons⟩

end AtomSystem
end AtomSubstrate
