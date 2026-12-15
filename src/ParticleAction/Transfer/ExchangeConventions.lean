import ParticleAction.TrialityWalk

/-!
# Omitted-class exchanges and aligned E8 keys

Flavor's pair labels are omitted native classes. ParticleAction's placed index instead
labels the aligned nonzero keys. The certified coordinate map is (2,0,1).
The raw clock exchange swaps omitted classes 0 and 1: reference key with
neither key, while fixing the clock key. The reference exchange swaps omitted
classes 1 and 2: neither key with clock key, while fixing the reference key.
These are different exchanges. The latter is not an element of the raw
clock-fixing group's generation action.

No theorem identifies these coordinates with mass-ordered e, mu, tau, or
with neutrino mass eigenstates. reference_omitted_pair_balance is a theorem
about a supplied invariant cost in omitted-class coordinates. Reading its
balanced pair as mu/tau additionally needs the physical charged-lepton basis
and its row identification. The printed PMNS row convention does not prove
that identification. Keeping both clock and reference rays fixes all three
keys (TrialityWalk.reference_ray_fixes_generations).
-/
noncomputable section
namespace ParticleAction.Transfer.ExchangeConventions
open ParticleAction

/-- The raw clock group's exchange, expressed in omitted-class coordinates. -/
def rawClockOmittedExchange : Equiv.Perm (Fin 3) := Equiv.swap 0 1
/-- Reference class 0 is fixed; the two other omitted classes are exchanged. -/
def referenceOmittedExchange : Equiv.Perm (Fin 3) := Equiv.swap 1 2

/-- This equivalence packages the existing certified map, without a second placement rule. -/
def indexTransport : Fin 3 ≃ Fin 3 where
  toFun := E8Substrate.Generation.omittedIndex
  invFun g := g+1
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def keyOfOmitted (o : Fin 3) := (E8Substrate.Generation.key (indexTransport.symm o)).val

theorem omitted_key_table : keyOfOmitted 0=(1,0) ∧ keyOfOmitted 1=(1,1) ∧
    keyOfOmitted 2=(0,1) := by decide +kernel

theorem raw_clock_transport (g : Fin 3) :
    indexTransport (FullGenerationOrbits.swapIndex g)=rawClockOmittedExchange (indexTransport g) :=
  TrialityWalk.clock_exchange_transport g

theorem reference_transport (g : Fin 3) :
    indexTransport (Equiv.swap 0 2 g)=referenceOmittedExchange (indexTransport g) :=
  TrialityWalk.reference_exchange_transport g

theorem exchanges_distinct : rawClockOmittedExchange ≠ referenceOmittedExchange := by
  decide +kernel

theorem reference_not_raw_clock_orbit (reverse : Bool) :
    ¬ FullGenerationOrbits.RawSameOrbit reverse 0 2 := by
  rw [FullGenerationOrbits.rawOrbit_iff]
  decide +kernel

theorem reference_balance_on_placed_keys (v : Fin 3 → ℂ) (h : v 1=v 2) :
    v (indexTransport 0)=v (indexTransport 2) := by
  change v 2=v 1
  exact h.symm

theorem raw_clock_balance_on_placed_keys (v : Fin 3 → ℂ) (h : v 0=v 1) :
    v (indexTransport 1)=v (indexTransport 2) := h

/-- Relabeling physical families remains extra data: a bijection alone does not select names. -/
theorem coordinate_bijection_does_not_select_names :
    ∃ f h : Equiv.Perm (Fin 3), f 0 ≠ h 0 := by
  exact ⟨1,Equiv.swap 0 1,by decide⟩

end ParticleAction.Transfer.ExchangeConventions
