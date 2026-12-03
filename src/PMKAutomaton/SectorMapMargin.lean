import PersistenceMechanics.MinimumMargin
import PMKAutomaton.CarrierRatio
import PMKAutomaton.GenerationClock
import PMKAutomaton.GenerationIndex
import PMKAutomaton.NodeCarriers
import PMKAutomaton.LineCount

/-!
# Sector Map and Margin: a conditional viable-radius reading

Round 3 reuses the fixed Capacity, Protocol, Governor and Toll results.
The generic correction theorem does not identify a coherent Hamiltonian
amplitude with a dissipative record-correction gain. Identifications names
all required bridges: disturbance W is the other-wall flip norm, gain is the
small-carrier amplitude in normalized tick units, viability is a CLOSED
record-radius condition, and cost is a positive price times correction rate.
These are application identifications, not consequences of LightSpectrum.

Under those identifications, robust persistence and Economy give
LightSpectrum's t=norm(delta)/k=R. R is the record radius in the SAME record
units as W, with k dimensionless. If 'disturbance units' instead means dividing
record displacement by W, the normalized radius is R/W=1/k, not t. This unit
distinction is explicit below. CarrierRatio's existing Economy relation then
reads norm(K)/k=R^3; no carrier ratio is numerically selected.

The overview inventories existing candidates only. Principal-phase aliasing
has a common pi-per-tick / piDelta-per-refresh bound, not a conversion from
record displacement to phase. Generation readouts and node reach are discrete
label/routing facts without a priced metric or failure threshold. A supplied
metric viable set or physical reference-record model also leaves its boundary
unselected. Internal axes number one versus three, but no theorem turns that
count into a viable radius or a square-root radius law. No candidate currently
forces a lepton/colour radius ratio, or separates up and down in that radius.
The aliasing capacity number itself is common, hence has ratio one rather
than sqrt(3). No physical viable set is invented to select either number.
-/
noncomputable section
namespace PMKAutomaton.SectorMapMargin
open PersistenceMechanics PMAction PMSubstrate

/-- Named physical identifications for one type. In particular, identifying
a coherent carrier amplitude with a real correction gain needs a common
clock/normalization and an admitted record evolution. -/
structure Identifications (delta : ℂ) (carrier W gain R price : ℝ)
    (viable : ℝ → Prop) (cost : ℝ → ℝ) : Prop where
 disturbance_is_flip : W=‖delta‖
 correction_is_carrier : gain=carrier
 viable_is_closed_radius : ∀ x, viable x ↔ |x|≤R
 correction_rate_pricing : ∀ g, cost g=MinimumMargin.correctionCost price g

/-- Conditional sector result: no numerical radius or gain is introduced. -/
theorem ratio_is_viable_radius (delta : ℂ) (carrier W gain R price : ℝ)
    (viable : ℝ → Prop) (cost : ℝ → ℝ)
    (hid : Identifications delta carrier W gain R price viable cost)
    (hW : 0<W) (hWR : W≤R) (hp : 0<price)
    (hg : MinimumMargin.Admissible W R gain)
    (heconomy : ∀ g, MinimumMargin.Admissible W R g → cost gain≤cost g) :
    ‖delta‖/carrier=R := by
 have hm : MinimumMargin.Minimizes W R price gain := by
  refine ⟨hg, fun g h => ?_⟩
  simpa only [hid.correction_rate_pricing] using heconomy g h
 have hs := MinimumMargin.cheapest_saturates W R price gain hW hWR hp hm
 simpa only [hid.disturbance_is_flip,hid.correction_is_carrier] using hs

/-- Radius in units of one disturbance magnitude: it is 1/gain. The ratio
t=W/gain equals the radius in record units, not its additional division by W. -/
theorem disturbance_normalized_radius (W R gain : ℝ) (hW : 0<W)
    (hs : W/gain=R) : R/W=1/gain := by
 rw [←hs, div_div, mul_comm gain W, ←div_div, div_self hW.ne']

/-- Reuse of the existing light-operator Economy identity after the radius
reading. This is not a new carrier law. -/
theorem carrier_ratio_of_radius (delta K s c : ℂ) (k R : ℝ) (hk : 0<k)
    (hs : ‖s‖=k) (hc : ‖c‖=k) (he : delta^3= -(K*c*s))
    (hr : ‖delta‖/k=R) : ‖K‖/k=R^3 := by
 calc
  ‖K‖/k = (‖delta‖/k)^3 := (CarrierRatio.economy_ratio delta K s c k hk hs hc he).symm
  _ = R^3 := by rw [hr]

/-- If one compared the common aliasing capacity numbers themselves, their
ratio would be one. This does not identify either number with record radius. -/
theorem common_aliasing_bound_not_sqrt_three :
    capacityTerm baseline/capacityTerm baseline=1 ∧
    capacityTerm baseline/capacityTerm baseline≠Real.sqrt 3 := by
 have hp : 0<capacityTerm baseline := by
  norm_num [capacityTerm,baseline]
  exact Real.pi_pos
 rw [div_self hp.ne']
 refine ⟨rfl, ?_⟩
 have hs := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
 intro h
 rw [←h] at hs
 norm_num at hs

/-- Free-radius witness in the GENERIC record model, not a physical sector
admission: a fixed disturbance and price allow every supplied radius >=1,
with Economy adapting its gain. Thus Economy alone cannot select that radius. -/
theorem generic_radius_family (R : ℝ) (hR : 1≤R) :
    MinimumMargin.Minimizes 1 R 1 (1/R) :=
 (MinimumMargin.minimum_iff 1 R 1 (1/R) (by norm_num) hR (by norm_num)).mpr rfl

end PMKAutomaton.SectorMapMargin
