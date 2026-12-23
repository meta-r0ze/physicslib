import E8Constants.ReferenceAnchor
import E8Action.Machine.CoherentRecordRestoration
import ParticleSubstrate.RefreshCost
import E8Constants.SectorObligations
import E8Substrate.ClockScale
import E8Constants.BudgetReadout
import ParticleSubstrate.SubstrateSchedule
import E8Constants.ReferenceMaintenanceLedger
import E8Constants.ReferenceRestoration
import PersistenceMechanics.PillarNecessity
import PersistenceMechanics.MinimumMargin

/-!
# A conditional repair model sampled once per refresh

This is a conditional steady execution. The position is the restored
doublet displacement, the scalar record is the pre-repair error envelope.
The latter is not the trace of the three-dimensional restoration map.
-/
noncomputable section
namespace ParticleSubstrate.ReservedRecord
open PersistenceMechanics PillarNecessity E8Constants SharedReference GaugeLedgers
open E8Action.ReferenceMaintenance SubstrateSchedule

/-- The two restoring words refer to the same reserved frame layout. -/
structure Period where
  layout : ReferenceLayout
  lepton : layout.refOf 0 = .L
  table : TableConsequences.Premises
  refresh : Refresh
  omitted : Choice
  chart : VectorChart omitted

instance : ProtocolReading Period where
  Coherent p := p.layout.refOf 0 = .L ∧ Restores reqSU2 reqSU2.toList ∧
    Restores reqY reqY.toList
  Present p := p.layout.refOf 1 = .L ∧
    bookedSlots p.refresh p.chart.axisBooking ⊆ p.refresh.active ∧
    ∀ r, p.table.f r = .weak → r ∈ reqSU2.toList
  necessary := by
    rintro p ⟨hl,hw,_⟩
    refine ⟨(shared p.layout).symm.trans hl, (reference_fits _ _).1, fun r hr => restoring_visits hw r ?_⟩
    exact ((TableConsequences.assignment p.table r).1).mp hr

/-- Margin inputs in displacement units. The record clock already prices
one synchronized period. A repair-event price is not a duration. -/
structure Scale where
  W : ℝ
  R : ℝ
  disturbance : 0 < W
  fits : W ≤ R

variable (p : Period) (a : Scale)

theorem Scale.radius_pos : 0 < a.R := a.disturbance.trans_le a.fits

/-- One reserved cell is replenished per period. A cap at one unit per
moved direction clips a feedback loop with any amplification at least one.
This cap is a physical input, not implied by the trace identity. -/
def model (g : ℝ) (hg : 1 ≤ g) : Model ReferenceDirections.RepairDisplacement Period where
  trace := fun _ => ⟨0,0,a.R,3⟩
  intake := p.layout.R.card
  demand := 1
  intake_nonneg := by positivity
  demand_nonneg := zero_le_one
  reserve_step := by
    intro t
    rw [reserved_single _ p.layout.nonempty p.layout.maximal]
    norm_num
  viable := {x | ‖x‖ < a.R}
  nonviable := by
    refine ⟨(a.R,0), ?_⟩
    change ¬ ‖(a.R,(0 : ℂ))‖ < a.R
    simp [Prod.norm_def, abs_of_pos a.radius_pos]
  radius := a.R
  radius_pos := a.radius_pos
  reference := 0
  recordBound := a.R
  mapGain := MinimumMargin.optimalGain a.W a.R
  mapGain_nonneg := div_nonneg a.disturbance.le a.radius_pos.le
  mapGain_le_one := (div_le_one a.radius_pos).mpr a.fits
  drift := a.W
  drift_pos := a.disturbance
  record_step := by
    intro t
    simp [MinimumMargin.optimalGain, div_mul_cancel₀ _ a.radius_pos.ne']
  protocol := p
  tollFloor := E8Substrate.ClockScale.periodTime E8Substrate.ClockScale.recordTick
  toll_nonneg := by rw [E8Substrate.ClockScale.recordTick_period]; exact zero_le_one
  gain := g
  feedbackBound := 3
  capped := true
  feedback_initial := by norm_num
  feedback_step := by
    intro t
    simp [min_eq_right (show (3 : ℝ) ≤ g * 3 by linarith)]

theorem persists (g : ℝ) (hg : 1 ≤ g) : Persists (model p a g hg) := by
  refine ⟨?_,?_,?_⟩
  · intro t d hd
    change ‖d‖ < a.R at hd
    exact ⟨le_rfl, by change ‖0 + d‖ < a.R; simpa using hd,
      by change |a.R - 0| ≤ a.R; simp [abs_of_pos a.radius_pos], le_rfl⟩
  · intro dt h T
    have hτ : 0 < (model p a g hg).tollFloor := by
      change 0 < E8Substrate.ClockScale.periodTime E8Substrate.ClockScale.recordTick
      rw [E8Substrate.ClockScale.recordTick_period]; exact zero_lt_one
    obtain ⟨N,hN⟩ := Pillars.toll_excludes_zeno hτ (fun i => (h i).2) T
    exact ⟨N,hN N le_rfl⟩
  · obtain ⟨_,hw,hy⟩ := ReferenceMaintenanceLedger.assignment_executable p.table
    exact ⟨p.lepton,hw,hy⟩

theorem six (g : ℝ) (hg : 1 ≤ g) :
    let r := model p a g hg
    Capacity r ∧ Margin r ∧ Map r ∧ Protocol r ∧ Toll r ∧ Governor r :=
  six_necessary _ (persists p a g hg)

/-- Price independence concerns the scalar law only. -/
theorem cheapest (g : ℝ) (hg : 1 ≤ g) (price : ℝ) (hp : 0 < price) :
    MinimumMargin.Minimizes a.W a.R price (model p a g hg).mapGain :=
  (MinimumMargin.minimum_iff _ _ _ _ a.disturbance a.fits hp).mpr rfl

/-- If one identifies the scalar envelope law itself with finite exact
restoration, the least-cost gain must be one. This fixes the ratio,
never the absolute disturbance or radius. -/
theorem exact_envelope_iff :
    (∃ n : ℕ, (1 - MinimumMargin.optimalGain a.W a.R)^n = 0) ↔ a.W = a.R := by
  constructor
  · rintro ⟨n,hn⟩
    have he : 1 - a.W/a.R = 0 := by
      by_contra h
      exact pow_ne_zero n h hn
    exact (div_eq_one_iff_eq a.radius_pos.ne').mp (sub_eq_zero.mp he).symm
  · intro h
    exact ⟨1, by simp [MinimumMargin.optimalGain,h,div_self a.radius_pos.ne']⟩

/-- The chosen cap matches the total trace of every exact finite
restorer. Matching the cap to that trace is a service convention. -/
theorem cap_trace (g : ℝ) (hg : 1 ≤ g)
    (K : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ)) (n : ℕ) (hK : (LinearMap.id - K)^n = 0) :
    (model p a g hg).feedbackBound = LinearMap.trace ℝ (ℝ × ℂ) K :=
  (ReferenceRestoration.finite_restore_trace K n hK).symm

/-- On clean input, the canonical word resets the live coordinate.
On the *closed* register an autonomous scalar contraction cannot
read any nonzero error: the second pass recovers the input. -/
theorem closed_readout_zero (req : Finset Res)
    (read : E8Action.ReferenceMaintenance.State Res → ℝ)
    (step : ∀ s, read (run req.toList s) =
      (1 - MinimumMargin.optimalGain a.W a.R) * read s)
    (s : E8Action.ReferenceMaintenance.State Res) : read s = 0 := by
  have h := step (run req.toList s)
  rw [canonical_twice, step] at h
  have hp : 0 < MinimumMargin.optimalGain a.W a.R := div_pos a.disturbance a.radius_pos
  have hu : MinimumMargin.optimalGain a.W a.R ≤ 1 := (div_le_one a.radius_pos).mpr a.fits
  have hn : 0 < MinimumMargin.optimalGain a.W a.R *
      (2 - MinimumMargin.optimalGain a.W a.R) := mul_pos hp (by linarith)
  refine (mul_eq_zero.mp (show _ * read s = 0 from ?_)).resolve_left hn.ne'
  linear_combination h

/-- Only a single nonzero displacement response is needed. If its
scalar correction reads the derivative of the exact repair, the
optimal gain is one, independently of normalization and direction. -/
theorem same_response_iff (q : RepairBudget.ExactRepair)
    (read : ReferenceDirections.RepairDisplacement → ℝ)
    (d : ReferenceDirections.RepairDisplacement) (hd : read d ≠ 0) :
    read (q.K d) = MinimumMargin.optimalGain a.W a.R * read d ↔ a.W = a.R := by
  rw [BudgetReadout.repair_derivative_id]
  change read d = a.W / a.R * read d ↔ _
  conv_lhs => lhs; rw [← one_mul (read d)]
  rw [mul_left_inj' hd, eq_comm, div_eq_one_iff_eq a.radius_pos.ne']

/-- The budget readout is forced for the normalized additive,
frame-independent convention. Actual feedback limiting is separate. -/
theorem cap_readout (g : ℝ) (hg : 1 ≤ g) (q : RepairBudget.ExactRepair)
    (f : Module.End ℝ ReferenceDirections.RepairDisplacement →ₗ[ℝ] ℝ)
    (hf : BudgetReadout.FrameIndependent f) (h : f BudgetReadout.P₁ = 1) :
    (model p a g hg).feedbackBound = f q.K.toLinearMap :=
  (BudgetReadout.budget_readout q f hf h).symm

/-- Every positive radius supports exact envelope reset on the same
period clock. The common radius is an unread freedom of this scalar
model. CoherentBudget.exact and GaugeWalkBudget.exact accept every
displacement, and ClockSites.gauge_stream_repair works for every live
doublet. Neither their reset nor the clock uses this envelope. The
site tolerance in SectorDisturbance.site_envelope has different units. -/
theorem free_radius (g : ℝ) (hg : 1 ≤ g) (r : ℝ) (hr : 0 < r) :
    ∃ b : Scale, b.W = r ∧ b.R = r ∧ (model p b g hg).mapGain = 1 ∧
      (model p b g hg).tollFloor = 1 ∧ Persists (model p b g hg) :=
  ⟨⟨r,r,hr,le_rfl⟩,rfl,rfl,div_self hr.ne',
    E8Substrate.ClockScale.recordTick_period,persists _ _ _ _⟩

/-- The existing moving homogeneous supply restores live error every
pass while retaining the incoming error on the outgoing record. Thus
the scalar law on even one nonzero arrival is an exact reset iff W=R.
The phase identification alone does not supply this open orbit. -/
theorem routed_response {d : ℕ} (e : Equiv.Perm (Fin d → ℤ))
    (comm : ∀ w x, e (x + w) = e x + w) (o : Fin d → ℤ) (moves : e o ≠ o)
    (s : (Fin d → ℤ) → ℝ × ℝ) (clean : ∀ x, (s x).2 = 0) (t : ℕ)
    (hit : (E8Action.RecordSupply.run o e t s (e⁻¹ o)).1 ≠ 0) :
    let out := E8Action.RecordSupply.run o e (t+1) s o
    out.1 = (1 - MinimumMargin.optimalGain a.W a.R) * out.2 ↔ a.W = a.R := by
  dsimp only
  rw [E8Action.HomogeneousRouting.homogeneous_forever e comm o moves s 0 clean (t+1) (by omega),
      E8Action.RecordSupply.disturbance_exported, eq_comm, mul_eq_zero, or_iff_left hit,
      sub_eq_zero, eq_comm (a := (1 : ℝ)), MinimumMargin.optimalGain,
      div_eq_one_iff_eq a.radius_pos.ne']

/-- Missing a whole correction at saturation violates the closed bound
under another outward disturbance. This says nothing about which
wall visits are needed to implement that correction. -/
theorem missed_at_saturation : a.R < a.R + a.W :=
  lt_add_of_pos_right _ a.disturbance

open Matrix E8Action.ConcreteFermion E8Substrate.ClockScale
  ReferenceDirections.DoubletChart RefreshCost

/-- A charged displacement on the occupied serial ray cannot be
repaired by waiting, even for a whole refresh. Any fixed linear live
readout sees the same common phase. CoherentBudget.exact instead
uses a prepared second copy and exports the input. This obstruction
allows displaced inputs to leave the ray or couple to other records. -/
theorem occupied_error_persists (m : ℝ) (v : Sites → ℂ)
    (hv : serialTick m 0 recordTick.electronUnits *ᵥ v =
      Complex.exp (((-recordTick.electronUnits : ℝ) : ℂ) * Complex.I) • v)
    (live : (Sites → ℂ) →ₗ[ℂ] Doublet)
    (d : ReferenceDirections.RepairDisplacement) (hd : d.2 ≠ 0)
    (hin : live v = input d) (t : ℕ) :
    let step := fun w => serialTick m 0 recordTick.electronUnits *ᵥ w
    ReferenceDirections.DoubletChart.displacement (live (step^[t] v)) ≠ 0 := by
  intro step
  let z := Complex.exp (((-recordTick.electronUnits : ℝ) : ℂ) * Complex.I)
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have ht : step^[t] v = z ^ t • v := by
    induction t with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      change serialTick m 0 recordTick.electronUnits *ᵥ _ = _
      rw [Matrix.mulVec_smul, hv, smul_smul, pow_succ]
  rw [ht, map_smul, hin]
  intro h
  have h₂ := congrArg Prod.snd h
  simp [ReferenceDirections.DoubletChart.displacement, input, tangent, referenceDoublet,
    hz, hd, Complex.I_ne_zero] at h₂

/-- The two right labels cannot by themselves be a second weak
doublet. A copy respecting even the sign exchange would have to
encode the two left labels identically. GaugeWalkBudget.repair_covariant
uses two copies with the same action instead. -/
theorem no_right_copy (f : Fin 2 → Fin 2)
    (equivariant : ∀ s, PacketGaugeActions.flipWeak (.inr (.inr (.inr (f s)))) =
      .inr (.inr (.inr (f s.rev)))) : ¬ Function.Injective f := by
  intro hi
  have h : f 0 = f (0 : Fin 2).rev := by
    simpa [PacketGaugeActions.flipWeak] using equivariant 0
  exact (by decide : (0 : Fin 2) ≠ (0 : Fin 2).rev) (hi h)

/-- A sterile complex amplitude alone cannot retain the three real
directions cleared by an exact linear reset. This bound counts
independent memory directions, not visits. -/
theorem single_tone_insufficient
    (T : (ReferenceDirections.RepairDisplacement × ℂ) →ₗ[ℝ]
      (ReferenceDirections.RepairDisplacement × ℂ))
    (hT : Function.Injective T) (reset : ∀ x, (T (x,0)).1 = 0) : False := by
  have h := E8Action.CoherentRecordRestoration.record_dimension_bound T hT reset
  rw [ReferenceDirections.displacement_dim, Complex.finrank_real_complex] at h
  omega

end ParticleSubstrate.ReservedRecord
