import PersistenceMechanics.PairStates
import HadronSubstrate.Composite

/-! # Pair dimensions before any occupation or binding rule -/
namespace AtomSubstrate
open HadronSubstrate.Nucleon (spinStates)
open PersistenceMechanics.PairStates

/-- Spin dimensions of a pair of nucleons. Selecting which subspace is held
requires an occupation rule. -/
theorem pair_dimensions :
    antisymmetricStates spinStates = 1 ∧ symmetricStates spinStates = 3 ∧
      unlikeStates spinStates = 4 := by
  rw [HadronSubstrate.Nucleon.spin_states]
  exact two_states

end AtomSubstrate
