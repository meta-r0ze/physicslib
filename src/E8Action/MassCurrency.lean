import E8Action.AlignedRestPhase
import E8Action.WallRest
import E8Substrate.OccupancyCost
import E8Substrate.E8Values

/-!
# One mass currency for admitted rest eigenmodes

OccupancyCost.massEvents is the only phase-to-event mass conversion: one
radian per Delta-tick refresh is one event. A clock operation, classical turn,
and resource-ledger entry are not thereby a radian. Cost equals mode mass
only under a separate admitted ledger/phase identification.

For a coherent unit tick with energy E and reference Evac, the exact reading
is Delta * arccos(cos(E-Evac)); on the positive principal branch it is
Delta*(E-Evac). This sums per-tick principal readings, not the principal
argument of the whole-refresh product. A different tick duration belongs
inside E-Evac. No branch, physical vacuum, or factor-order law is selected.

The exact domain-wall light energy is DetuningGap.lightGap; WallRest proves
its eigenvector. The effective flavor singular energies of the retired light-spectrum route
use the same conversion by substituting plusSmall/plusLarge (or reverseSmall/
reverseLarge) for E. Their identification with a physical coherent tick and
with the full domain-wall spectrum is additional data: the exact lightGap
is not identically the leading seesaw value delta squared.

An Economy kernel has eigenvalue zero, hence zero first-order phase and zero
event mass. It cannot equal the priced unit event. Substrate-unit calibration
and calibration by a later nonzero rest phase are distinct readings; the latter
requires an admitted correction and a physical occupied-sector identification.
The rest line hamiltonian 0 δ is the aligned-root line at rest (`RootFermion.root_rest`).
-/
noncomputable section
namespace E8Action.MassCurrency
open Matrix E8Substrate.OccupancyCost

/-- Exact vacuum-relative, one-tick principal phase in the canonical currency. -/
theorem energy_events (E Evac : ℝ) :
 massEvents (AlignedRestPhase.eigenphase
  (Complex.exp (-Complex.I*(E:ℂ))*star (Complex.exp (-Complex.I*(Evac:ℂ)))))=
 (E8Substrate.E8Values.Delta : ℝ)*TwoStreamDispersion.restPhase (E-Evac) := by
 have h := AlignedRestPhase.relative_eigenphase E Evac 1
 simp only [Complex.ofReal_one,mul_one,one_mul] at h
 rw [h,massEvents_eq]

/-- Unwrapping is valid only on the stated positive principal branch. -/
theorem principal_energy_events (E Evac : ℝ) (h0 : 0≤E-Evac)
 (hpi : E-Evac≤Real.pi) :
 massEvents (AlignedRestPhase.eigenphase
  (Complex.exp (-Complex.I*(E:ℂ))*star (Complex.exp (-Complex.I*(Evac:ℂ)))))=
 (E8Substrate.E8Values.Delta : ℝ)*(E-Evac) := by
 rw [energy_events,TwoStreamDispersion.restPhase]
 rw [Real.arccos_cos h0 hpi]

/-- The existing exact domain-wall eigenmode uses the same mass currency. -/
theorem domain_wall_events (delta : ℝ) :
 (∃ psi : ConcreteFermion.Sites → ℂ,psi≠0 ∧
 ConcreteFermion.hamiltonian 0 delta*ᵥpsi=(DetuningGap.lightGap delta:ℂ) • psi) ∧
 massEvents (AlignedRestPhase.eigenphase
 (Complex.exp (-Complex.I*(DetuningGap.lightGap delta:ℂ))))=
 (E8Substrate.E8Values.Delta : ℝ)*TwoStreamDispersion.restPhase (DetuningGap.lightGap delta) := by
 refine ⟨WallRest.light_eigenvalue delta,?_⟩
 rw [AlignedRestPhase.active_rest_phase,massEvents_eq]

/-- Exact full-wall energies cannot be silently replaced by their leading
seesaw asymptote in an exact currency theorem. -/
theorem exact_gap_not_leading : DetuningGap.lightGap 1 ≠ (1:ℝ)^2 := by
 intro h
 have hr := DetuningGap.gap_relation 1
 rw [h] at hr
 norm_num at hr

/-- Zero is the attained lower endpoint of the principal event-mass reading. -/
theorem zero_principal_is_minimum (z : ℂ) :
 massEvents (AlignedRestPhase.eigenphase (1:ℂ))≤massEvents (AlignedRestPhase.eigenphase z) := by
 simp only [AlignedRestPhase.eigenphase,Complex.one_re,Real.arccos_one,massEvents_zero]
 rw [massEvents_eq]
 exact mul_nonneg (by norm_num [E8Substrate.E8Values.Delta_eq]) (Real.arccos_nonneg _)

/-- A coherent kernel is fixed for the whole refresh; its per-tick reading
is zero and differs from the unit price. No identity of its particle is inferred. -/
theorem kernel_currency {n : Type*} [Fintype n] [DecidableEq n]
 (H : Matrix n n ℂ) (psi : n → ℂ) (h : H*ᵥpsi=0) :
 (∀ t : ℝ,NormedSpace.exp ((-Complex.I*(t:ℂ)) • H)*ᵥpsi=psi) ∧
 massEvents (AlignedRestPhase.eigenphase (1:ℂ))=0 ∧
 massEvents (AlignedRestPhase.eigenphase (1:ℂ))≠cost {events := 1} := by
 have hz : AlignedRestPhase.eigenphase (1:ℂ)=0 := by
  simp [AlignedRestPhase.eigenphase]
 refine ⟨?_,by rw [hz,massEvents_zero],?_⟩
 · intro t
   have hh : H*ᵥpsi=(0:ℂ) • psi := by simpa using h
   simpa using AlignedRestPhase.exponential_eigenvector H psi 0 (-Complex.I*(t:ℂ)) hh
 · rw [hz]
   exact zero_phase_not_unit

/-- One principal-phase line has at most pi*Delta events per refresh. -/
theorem line_events_le (z : ℂ) :
 massEvents (AlignedRestPhase.eigenphase z)≤Real.pi*(E8Substrate.E8Values.Delta:ℝ) := by
 rw [massEvents_eq]
 simpa [E8Substrate.E8Values.Delta_eq,E8Substrate.capacityTerm,E8Substrate.baseline] using AlignedRestPhase.line_phase_bound z

/-- If the electron is one event, a state above the line capacity in those
same units cannot be a principal eigenmode of that single line. -/
theorem single_line_unit_obstruction (z : ℂ) (heavy : ℝ)
 (hh : Real.pi*(E8Substrate.E8Values.Delta:ℝ)<heavy)
 (hid : massEvents (AlignedRestPhase.eigenphase z)=heavy) : False := by
 have hb := line_events_le z
 linarith

/-- Economy's first-order zero and the one-line upper bound use one currency.
A later electron calibration must supply its own nonzero correction. -/
theorem zero_and_line_capacity (z : ℂ) :
 massEvents 0=0 ∧ massEvents 0≠cost {events := 1} ∧
 massEvents (AlignedRestPhase.eigenphase z)≤Real.pi*(E8Substrate.E8Values.Delta:ℝ) :=
 ⟨massEvents_zero,zero_phase_not_unit,line_events_le z⟩

end E8Action.MassCurrency
