import E8Transfer.NodeElimination
import E8Transfer.ReferenceRouting
import E8Constants.ExchangeAxis
import E8Action.NodeAmplitude
import E8Action.Machine.ReferenceClassHop
import ParticleSubstrate.HandoffAdmittance
import ParticleSubstrate.TypedModes

/-!
# Reference-node routing is wall-specific, not a carrier-ratio law

The reference's vector class supplies the direct class shift; the other two
shifts touch that class. This is class incidence on the reference wall, not
an assertion that every vector displacement avoids the internal reference
axis: two of its eight displacements touch that axis. All spinor and
conjugate-spinor displacements touch it.

ReferenceClassHop.stationary_iff suppresses direct exchange out of class zero
on the reference wall's light chirality. It says nothing about the opposite
wall. An arbitrary opposite-wall block annihilates the reference because the
reference has no support there. The explicit nonzero block below preserves
that reference while acting on the opposite wall. Thus the tree distinguishes
the walls, and the requested same-law construction stops at this boundary.

The scalar network implications remain valid: a calibrated leg has magnitude
sqrt(alpha), and a floating equal-leg network has admittance alpha/2. Reading
these as k/K still requires a direct-carrier normalization, the physical
restoring process, port boundary conditions and a common clock on each wall.
Closure's label-invariant price premise and a supplied current calibration
do not provide those identifications. No physical carrier ratio, light-spectrum
ratio, shared species prediction or numerical value is exported here.
-/
noncomputable section
namespace ParticleSubstrate.NodeCarriers
open Matrix E8Action ConcreteFermion

/-- Class-incidence routing on the reference wall, for nonzero glue classes.
It does not classify each of the eight displacement vectors as a path. -/
theorem reference_class_direct (r a : E8Substrate.Glue)
 (hr : r≠0) (ha : a≠0) : E8Transfer.ReferenceRouting.Direct r a ↔ a=r :=
 E8Transfer.ReferenceRouting.direct_iff r a hr ha

/-- Every other admissible shift has a starting class touching the reference.
This is the negation of a universal direct route, not a count of node events. -/
theorem other_class_touches (r a : E8Substrate.Glue)
 (hr : r≠0) (ha : a≠0) (har : a≠r) :
 ∃ f : E8Substrate.Glue, f≠0 ∧ f+a≠0 ∧ (f=r ∨ f+a=r) := by
 have hn : ¬E8Transfer.ReferenceRouting.Direct r a := by
  rw [reference_class_direct r a hr ha]
  exact har
 by_contra h
 apply hn
 intro f hf hfa
 exact ⟨fun he => h ⟨f,hf,hfa,Or.inl he⟩,
   fun he => h ⟨f,hf,hfa,Or.inr he⟩⟩

/-- The axis count is different from the class-incidence routing rule. -/
theorem internal_axis_counts :
 (Finset.univ.filter fun d : CarrierEvents.Carrier 0 => CarrierEvents.vector d 0=0).card=6 ∧
 (Finset.univ.filter fun d : CarrierEvents.Carrier 0 => CarrierEvents.vector d 0≠0).card=2 ∧
 (∀ d : CarrierEvents.Carrier 1,CarrierEvents.vector d 0≠0) ∧
 (∀ d : CarrierEvents.Carrier 2,CarrierEvents.vector d 0≠0) := by
 refine ⟨E8Constants.ExchangeAxis.vector_free,E8Constants.ExchangeAxis.vector_touch,?_,?_⟩
 · intro d; exact E8Constants.ExchangeAxis.spinor_ne 1 (by decide +kernel) d
 · intro d; exact E8Constants.ExchangeAxis.spinor_ne 2 (by decide +kernel) d

/-- A vector-class displacement can touch the internal reference axis.
Thus the universal vector-avoids-axis reading is false even though the
vector class is the direct class shift in the incidence rule. -/
theorem vector_axis_counterexample :
 ∃ d : CarrierEvents.Carrier 0,CarrierEvents.vector d 0≠0 := by
 have hc : 0<(Finset.univ.filter fun d : CarrierEvents.Carrier 0 =>
   CarrierEvents.vector d 0≠0).card := by
  rw [E8Constants.ExchangeAxis.vector_touch]
  norm_num
 obtain ⟨d,hd⟩ := Finset.card_pos.mp hc
 exact ⟨d,(Finset.mem_filter.mp hd).2⟩

/-- TypedModes places the reference axis in the internal carrier factor. -/
theorem reference_internal_axis :
 CarrierEvents.vector TypedModes.internalReference=![2,0,0,0] ∧
 SectorCharge.axis 0 TypedModes.internalReference=0 := TypedModes.reference_axis

/-- The exact wall-specific direct-exchange law; no other-wall entry occurs. -/
theorem reference_wall_direct_zero
 (X : Fin 3 → Fin 3 → Spin) (hX : ∀ a b,ReferenceClassHop.Conserving (X a b))
 (h00 : X 0 0=0) (r : Fin 2 → ℂ) (hr : r≠0)
 (hs : ReferenceClassHop.act X (ReferenceClassHop.reference r)=0) :
 X 0 1 2 2=0 ∧ X 0 2 2 2=0 :=
 (ReferenceClassHop.stationary_iff X hX h00 r hr).mp hs

/-- After the same stationarity test each such block kills all light
reference-wall states, not just the chosen nonzero reference. -/
theorem reference_wall_kills_light (Y : Spin)
 (hY : ReferenceClassHop.Conserving Y) (hz : Y 2 2=0)
 (v : Fin 4 → ℂ) (h0 : v 0=0) (h1 : v 1=0) : Y*ᵥ v=0 :=
 ReferenceClassHop.out_of_reference_kills_light Y hY hz v h0 h1

/-- Every opposite-wall block is invisible to the stationary reference.
These are spacetime/wall matrices; no internal-axis Dirac placement is used. -/
theorem other_wall_invisible (B : Spin) (r : Fin 2 → ℂ) :
 fromBlocks B 0 0 (0 : Spin)*ᵥ ChiralityConvention.physicalBackground r=0 := by
 rw [ChiralityConvention.physicalBackground_apply]
 ext x
 rcases x with i | i <;>
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Even arbitrary class-to-class opposite-wall exchanges leave the
reference unchanged. The added term uses the same class-indexed reference
as ReferenceClassHop.act, rather than an internal-axis spin placement. -/
theorem independent_other_wall_exchange
 (X B : Fin 3 → Fin 3 → Spin) (r : Fin 2 → ℂ)
 (hs : ReferenceClassHop.act X (ReferenceClassHop.reference r)=0) :
 (fun b => ReferenceClassHop.act X (ReferenceClassHop.reference r) b +
   ∑ a,fromBlocks (B a b) 0 0 (0 : Spin)*ᵥ ReferenceClassHop.reference r a)=0 := by
 funext b
 rw [congrFun hs b]
 simp only [Pi.zero_apply,zero_add]
 apply Finset.sum_eq_zero
 intro a _
 by_cases ha : a=0
 · simp [ReferenceClassHop.reference,ha,other_wall_invisible]
 · simp [ReferenceClassHop.reference,ha]

/-- A nonzero, conserving opposite-wall block can preserve the reference.
Reference stationarity alone cannot impose the reference-wall suppression
on this block. This is a local algebra counterexample, not mode admission. -/
theorem wall_asymmetry (r : Fin 2 → ℂ) :
 fromBlocks (1 : Spin) 0 0 (0 : Spin)*ᵥ ChiralityConvention.physicalBackground r=0 ∧
 (fromBlocks (1 : Spin) 0 0 (0 : Spin)) (Sum.inl 2) (Sum.inl 2)=1 ∧
 ReferenceClassHop.Conserving (1 : Spin) := by
 refine ⟨other_wall_invisible 1 r,?_,?_⟩
 · simp
 · constructor
   · simp
   · intro j; simp

/-- The nonzero opposite-wall witness has unit magnitude, different from
both proposed node attenuations. No physical rate is selected by this witness. -/
theorem unit_not_node_attenuation :
 (1 : ℝ)≠Real.sqrt E8Substrate.causalCoupling ∧
 (1 : ℝ)≠E8Substrate.causalCoupling/2 := by
 obtain ⟨hp,hl⟩ := E8Substrate.causalCoupling_bounds
 have hs := Real.sq_sqrt hp.le
 constructor
 · intro h
   rw [←h] at hs
   nlinarith
 · intro h
   linarith

/-- The existing calibrated current fixes through weight, conditional on
that current law. It does not fix any Hamiltonian carrier coefficient. -/
theorem calibrated_weight {w : ℝ}
 (h : ∀ nL nR,ParticleSubstrate.HandoffAdmittance.leftOutflow w nL nR-nL=
   E8Substrate.causalCoupling*(nR-nL)) : w=E8Substrate.causalCoupling :=
 ParticleSubstrate.HandoffAdmittance.through_eq_conductance h

/-- Conditional one-leg amplitude identity. Equating this amplitude to k/K
is a separate carrier identification; it is not supplied by class routing. -/
theorem one_leg_magnitude (t : ℝ) (h : t^2=E8Substrate.causalCoupling) :
 |t|=Real.sqrt E8Substrate.causalCoupling := E8Transfer.NodeElimination.one_leg t _ h

/-- Conditional floating equal-leg admittance; this is not a fixed-port or
an opposite-wall carrier-amplitude theorem. -/
theorem two_leg_admittance :
 1/(1/E8Substrate.causalCoupling+1/E8Substrate.causalCoupling)=
 E8Substrate.causalCoupling/2 := NodeAmplitude.node_series _

end ParticleSubstrate.NodeCarriers
