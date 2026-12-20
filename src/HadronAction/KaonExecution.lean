import HadronAction.PionExecution
import HadronAction.MesonInventory
import HadronAction.InterfaceBilling
import HadronSubstrate.ChannelShares
import HadronSubstrate.StrangeCarrier
import PersistenceMechanics.StateIdentity
import E8Action.Execution.MovingRecord
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Kaons as seven-line composites

The library's K allocation (`MesonLines.kaonPlus_lines`, `kaonPlus_binding_holds`) is seven part
lines plus one interface line: the `χ + σ = 7` cells of `StrangeCarrier.kaon_occupancy` are the
two colour-singlet constituent lines and the strange line's `σ = 5` direction-register lines. So
K is not a two-slot execution; it is the `n = 7` line execution on the common minimum clock
(`PionExecution.lineClock`, `lineExecution`).

**The binding.** The cover binding is excluded by `open_cover_not_coherent` and the light
`unitShare = 1/14` flip does not apply. The strange-line exchange with the light partner is the
half-turn share `ChannelShares.halfTurnShare = π/14 = CKM.s12`
(`halfTurnShare_eq_s12`); it appears as the shared binding coupling `−χ · halfTurnShare` of both
kaon rows (the price link is proved in HadronConstants `kaon_binding_coupling`). The derived
`strangeExchangeBinding` has that share as its coupling `J`; it is nonzero and coherent
(`strangeExchangeBinding_coherent`).

**K⁺'s charged line.** The K⁺ interface has capacity `π` (one line). Its charged-return work is
the same `9 − (σ − χ)α/χ` per refresh as for π⁺ (`chargedReturns_kaonPlus = 9`). However
`kaonPlusOverhead` over a refresh is `K⁺ − 7πΔ`, which is strictly larger: the line cannot carry
only the charged returns while the seven part lines are within `π`; the remaining content /
strange residual sits on the same line (`kaonPlusOverhead_eq_row`, HadronConstants
`pionPlusChargedTotal_lt_kaonPlusOverhead_refresh`). K⁰ likewise has one neutral line (its row
exceeds seven full lines).

**The content difference and its owner.** The extra-light-d content is owned by the held
coordinate support: `χ + σ = 7` line cells of `StrangeCarrier.kaon_occupancy` on the line-bearing
kaon, with one extra closing orientation carrying half (`contentPerExtraLightD`, HadronConstants
`kaon_content_support`). Thus K⁰'s remainder is `(σ+χ)/2 = 3.5` per extra light d and K⁺'s is 0;
all four old free kaon content coefficients (`Dπ`, `−1/√2`, `Dσ`, `−σ`) are deleted. Both kaon
rows share the hold/strange-step, the binding coupling `−χ·halfTurnShare` and the charge load;
K⁺ carries the charged term 9 (`chargedReturns_kaonPlus`). The inventory below has owners: the
seven line parts, the binding, and the interface.
-/

noncomputable section
namespace HadronAction.KaonExecution

open PersistenceMechanics OperationalBilling
open PersistenceMechanics.PillarNecessity
open PersistenceMechanics.UnitaryPillars
open PersistenceMechanics.Execution.CompositeExecution
open E8Action.Execution.MovingRecord
open HadronAction.PionExecution

/-! ## The strange-exchange binding -/

theorem halfTurnShare_pos : HadronSubstrate.ChannelShares.halfTurnShare > 0 := by
  unfold HadronSubstrate.ChannelShares.halfTurnShare
    HadronSubstrate.ChannelShares.quarkChannels
  positivity

theorem halfTurnShare_ne_zero : HadronSubstrate.ChannelShares.halfTurnShare ≠ 0 :=
  ne_of_gt halfTurnShare_pos

/-- The s̄ ↔ light half-turn exchange share is the CKM angle `s12`. -/
theorem halfTurnShare_eq_s12' :
    HadronSubstrate.ChannelShares.halfTurnShare = ParticleTransfer.CKM.s12 :=
  HadronSubstrate.ChannelShares.halfTurnShare_eq_s12

/-- **The kaon binding.** The strange line exchanges with its light partner by a half-turn
(`ChannelShares.halfTurnShare = π/14 = CKM.s12`). The coupling is that share; it is nonzero, so
the two-component protocol is a locked eigenmode and without it the drives wind apart. -/
def strangeExchangeBinding : UnitaryProtocol :=
  movingProtocol 1 HadronSubstrate.ChannelShares.halfTurnShare
    (lightEnergy 1 HadronSubstrate.ChannelShares.halfTurnShare)
    (by norm_num)
    (lightMode 1 HadronSubstrate.ChannelShares.halfTurnShare)
    (lightMode_both 1 HadronSubstrate.ChannelShares.halfTurnShare halfTurnShare_ne_zero)

/-- The binding's coupling is the half-turn share: the s̄ ↔ light exchange is the coupling. -/
theorem strangeExchangeBinding_coupling :
    strangeExchangeBinding.J = (HadronSubstrate.ChannelShares.halfTurnShare : ℂ) := rfl

theorem strangeExchangeBinding_coupling_s12 :
    strangeExchangeBinding.J = (ParticleTransfer.CKM.s12 : ℂ) := by
  rw [strangeExchangeBinding_coupling, halfTurnShare_eq_s12']

theorem strangeExchangeBinding_ne_zero : strangeExchangeBinding.J ≠ 0 := by
  rw [strangeExchangeBinding_coupling]
  exact Complex.ofReal_ne_zero.mpr halfTurnShare_ne_zero

/-- **The kaon binding is coherent.** -/
theorem strangeExchangeBinding_coherent : strangeExchangeBinding.Coherent :=
  movingProtocol_coherent 1 HadronSubstrate.ChannelShares.halfTurnShare
    (lightEnergy 1 HadronSubstrate.ChannelShares.halfTurnShare)
    (by norm_num)
    (lightMode 1 HadronSubstrate.ChannelShares.halfTurnShare)
    (lightMode_both 1 HadronSubstrate.ChannelShares.halfTurnShare halfTurnShare_ne_zero)
    halfTurnShare_ne_zero

/-! ## K⁺ and K⁰ executions: seven line parts, one interface line -/

/-- One interface line for a seven-part kaon. -/
def kaonInterface (ov : ℝ) (hov : 0 ≤ ov) :
    PersistenceMechanics.Execution.Interface 7 (Fin 7) :=
  lineInterfaceWithCapacity (n := 7) ov hov Real.pi

/-- The K⁺ execution: seven line parts, the derived strange-exchange binding, one interface line. -/
def kaonPlusExecution (q : Fin 7 → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (ov : ℝ) (hov : 0 ≤ ov) (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ) :=
  lineExecution q τ hτ strangeExchangeBinding (kaonInterface ov hov) d hd θ hθ

/-- The K⁰ execution: the same seven parts and binding, one neutral line (its row also exceeds
seven full lines). -/
def kaon0Execution (q : Fin 7 → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (ov : ℝ) (hov : 0 ≤ ov) (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ) :=
  lineExecution q τ hτ strangeExchangeBinding (kaonInterface ov hov) d hd θ hθ

theorem kaonPlus_linked (q : Fin 7 → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (ov : ℝ) (hov : 0 ≤ ov) (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ) :
    (kaonPlusExecution q τ hτ ov hov d hd θ hθ).WholeLinked :=
  lineExecution_linked q τ hτ strangeExchangeBinding (kaonInterface ov hov) d hd θ hθ

theorem kaon0_linked (q : Fin 7 → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (ov : ℝ) (hov : 0 ≤ ov) (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ) :
    (kaon0Execution q τ hτ ov hov d hd θ hθ).WholeLinked :=
  lineExecution_linked q τ hτ strangeExchangeBinding (kaonInterface ov hov) d hd θ hθ

theorem kaonPlus_pillars (q : Fin 7 → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (ov : ℝ) (hov : 0 ≤ ov) (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ)
    (hπ : θ ≤ Real.pi) :
    let m := (kaonPlusExecution q τ hτ ov hov d hd θ hθ).whole.model
    Capacity m ∧ Margin m ∧ Map m ∧ Protocol m ∧ Toll m ∧ Governor m :=
  lineExecution_pillars q τ hτ strangeExchangeBinding (kaonInterface ov hov) d hd θ hθ hπ

theorem kaon0_pillars (q : Fin 7 → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (ov : ℝ) (hov : 0 ≤ ov) (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ)
    (hπ : θ ≤ Real.pi) :
    let m := (kaon0Execution q τ hτ ov hov d hd θ hθ).whole.model
    Capacity m ∧ Margin m ∧ Map m ∧ Protocol m ∧ Toll m ∧ Governor m :=
  lineExecution_pillars q τ hτ strangeExchangeBinding (kaonInterface ov hov) d hd θ hθ hπ

theorem kaonPlus_persists (q : Fin 7 → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (ov : ℝ) (hov : 0 ≤ ov) (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ)
    (hπ : θ ≤ Real.pi)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m * τ ≤ Real.pi)
    (hfit : ov ≤ Real.pi + (7 * Real.pi - ∑ i, lightEnergy (q i).ε (q i).m * τ)) :
    (kaonPlusExecution q τ hτ ov hov d hd θ hθ).Persists := by
  have hfit' : ov ≤ Real.pi + (((7 : ℕ) : ℝ) * Real.pi -
      ∑ i, lightEnergy (q i).ε (q i).m * τ) := by
    simpa using hfit
  exact lineExecution_persists q τ hτ strangeExchangeBinding (kaonInterface ov hov) d hd θ hθ
    strangeExchangeBinding_coherent hπ hq hfit' rfl rfl rfl rfl

theorem kaon0_persists (q : Fin 7 → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (ov : ℝ) (hov : 0 ≤ ov) (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ)
    (hπ : θ ≤ Real.pi)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m * τ ≤ Real.pi)
    (hfit : ov ≤ Real.pi + (7 * Real.pi - ∑ i, lightEnergy (q i).ε (q i).m * τ)) :
    (kaon0Execution q τ hτ ov hov d hd θ hθ).Persists := by
  have hfit' : ov ≤ Real.pi + (((7 : ℕ) : ℝ) * Real.pi -
      ∑ i, lightEnergy (q i).ε (q i).m * τ) := by
    simpa using hfit
  exact lineExecution_persists q τ hτ strangeExchangeBinding (kaonInterface ov hov) d hd θ hθ
    strangeExchangeBinding_coherent hπ hq hfit' rfl rfl rfl rfl

/-! ## Kaon catch-all owner hooks -/

/-- Owners of the seven-line kaon inventory: the seven line parts, the binding, the interface. -/
abbrev KaonOwner := Fin 7 ⊕ Bool

/-- The seven line mode visits per refresh, priced at their occupied demand. -/
def kaonPartVisits (q : Fin 7 → LightParams) (τ : ℝ) (hτ : 0 < τ) :
    OperationalBilling.Cycle (Fin 43 × Fin 7) KaonOwner 43 where
  slot := Prod.fst
  owner := fun op => Sum.inl op.2
  price := fun op => (lineParts q τ hτ op.2).model.demand
  price_nonneg := fun op => (lineParts q τ hτ op.2).model.demand_nonneg

/-- The binding account, one symbolic nonnegative operation per tick. -/
def kaonBindingOps (ov : ℝ) (hov : 0 ≤ ov) :
    OperationalBilling.Cycle (Fin 43) KaonOwner 43 where
  slot := id
  owner := fun _ => Sum.inr false
  price := fun _ => ov
  price_nonneg := fun _ => hov

/-- One interface line, interface-owned. -/
def kaonInterfaceOps (p : ℝ) (hp : 0 ≤ p) :
    OperationalBilling.Cycle (Fin 43 × Fin 1) KaonOwner 43 :=
  NucleonInventory.interfaceLinesFor (Sum.inr true : KaonOwner) (fun _ => p) (fun _ => hp)

/-- A kaon refresh inventory: seven line visits, the binding account, one interface line. -/
def kaonCycle (q : Fin 7 → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (ov : ℝ) (hov : 0 ≤ ov) (linePrice : ℝ) (hline : 0 ≤ linePrice) :
    OperationalBilling.Cycle (((Fin 43 × Fin 7) ⊕ Fin 43) ⊕ (Fin 43 × Fin 1)) KaonOwner 43 :=
  ((kaonPartVisits q τ hτ).append (kaonBindingOps ov hov)).append
    (kaonInterfaceOps linePrice hline)

theorem workAt_append {Op₁ Op₂ Account : Type*} [Fintype Op₁] [Fintype Op₂]
    (B₁ : OperationalBilling.Cycle Op₁ Account 43) (B₂ : OperationalBilling.Cycle Op₂ Account 43)
    (t : Fin 43) :
    (B₁.append B₂).workAt t = B₁.workAt t + B₂.workAt t := by
  unfold OperationalBilling.Cycle.workAt OperationalBilling.Cycle.append
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rfl

theorem kaonPartVisits_workAt (q : Fin 7 → LightParams) (τ : ℝ) (hτ : 0 < τ) (t : Fin 43) :
    (kaonPartVisits q τ hτ).workAt t =
      ∑ i, (lineParts q τ hτ i).model.demand := by
  unfold OperationalBilling.Cycle.workAt kaonPartVisits
  rw [Fintype.sum_prod_type, Finset.sum_eq_single t]
  · simp
  · intro s _ hs
    simp [hs]
  · simp

theorem kaonBindingOps_workAt (ov : ℝ) (hov : 0 ≤ ov) (t : Fin 43) :
    (kaonBindingOps ov hov).workAt t = ov := by
  unfold OperationalBilling.Cycle.workAt kaonBindingOps
  rw [Finset.sum_eq_single t]
  · simp
  · intro s _ hs
    simp [hs]
  · simp

theorem kaonInterfaceOps_workAt (p : ℝ) (hp : 0 ≤ p) (t : Fin 43) :
    (kaonInterfaceOps p hp).workAt t = p := by
  unfold kaonInterfaceOps
  rw [NucleonInventory.line_workFor]
  simp

theorem kaonCycle_workAt (q : Fin 7 → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (ov : ℝ) (hov : 0 ≤ ov) (linePrice : ℝ) (hline : 0 ≤ linePrice) (t : Fin 43) :
    (kaonCycle q τ hτ ov hov linePrice hline).workAt t =
      (∑ i, (lineParts q τ hτ i).model.demand) + ov + linePrice := by
  unfold kaonCycle
  rw [workAt_append, workAt_append, kaonPartVisits_workAt, kaonBindingOps_workAt,
    kaonInterfaceOps_workAt]

theorem kaonCycle_total (q : Fin 7 → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (ov : ℝ) (hov : 0 ≤ ov) (linePrice : ℝ) (hline : 0 ≤ linePrice) :
    (∑ op, (kaonCycle q τ hτ ov hov linePrice hline).price op) =
      (E8Substrate.E8Values.Delta : ℝ) *
        ((∑ i, (lineParts q τ hτ i).model.demand) + ov + linePrice) := by
  rw [← OperationalBilling.Cycle.workAt_total]
  simp only [kaonCycle_workAt, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, E8Substrate.E8Values.Delta_eq]


/-- The kaon interface operations preserve the seven-part common clock. -/
theorem kaonInterfaceOps_preserves_clock (q : Fin 7 → LightParams) (τ : ℝ) (hτ : 0 < τ)
    (p : ℝ) (hp : 0 ≤ p) (op : Fin 43 × Fin 1) :
    (classifiedCycle (kaonInterfaceOps p hp) lineClock
      (fun _ => lineAtTick q τ hτ 0) (fun _ => lineAtTick q τ hτ 0)).owner op = false := by
  simp [classifiedCycle]


/-! ## Valid returns with all the kaon's held readings -/

open E8Constants.CarrierDirectionRegister in
/-- A candidate state of a line-bearing meson: colour pair, line orientation, direction. -/
abbrev KaonConfig :=
  HadronAction.MesonInventory.ColourState × Bool × E8Constants.CarrierDirectionRegister.Direction

theorem heldReading_kaonPlus :
    HadronAction.HadronForm.heldReading HadronSubstrate.Composite.kaonPlus = id := by
  unfold HadronAction.HadronForm.heldReading
  simp [HadronAction.HadronForm.kaonPlus_open]

theorem heldReading_kaon0 :
    HadronAction.HadronForm.heldReading HadronSubstrate.Composite.kaon0 = id := by
  unfold HadronAction.HadronForm.heldReading
  simp [HadronAction.HadronForm.kaon0_open]

/-- The readings K⁺ actually holds: colour-blind electric, the open orientation
(`heldReading kaonPlus = id`) and the s̄ direction register. -/
def kaonHeldReading :
    KaonConfig → Unit × Bool × E8Constants.CarrierDirectionRegister.Direction :=
  fun x => ((), HadronAction.HadronForm.heldReading HadronSubstrate.Composite.kaonPlus x.2.1,
    x.2.2)

/-- **The valid colour returns of K⁺ are still nine.** The orientation and direction readings
do not depend on the colour state, so over each held non-colour state all nine q q̄ colour states
remain valid: the held readings of a line-bearing open meson do not separate colour states. -/
theorem kaon_held_valid_returns
    (r : HadronAction.MesonInventory.ColourState)
    (d : E8Constants.CarrierDirectionRegister.Direction) :
    let S := PersistenceMechanics.StateIdentity.validReturns kaonHeldReading
      (Finset.univ : Finset KaonConfig)
      ((r, true, d) : KaonConfig)
    S.card = 9 ∧ (S.image Prod.fst).card = 9 := by
  intro S
  have hS : S = Finset.univ.filter (fun x : KaonConfig =>
      x.2.1 = true ∧ x.2.2 = d) := by
    ext x
    rcases x with ⟨c, o, dd⟩
    simp [S, PersistenceMechanics.StateIdentity.validReturns, kaonHeldReading,
      heldReading_kaonPlus]
  have hprod : S = (Finset.univ : Finset HadronAction.MesonInventory.ColourState) ×ˢ
      ({true} : Finset Bool) ×ˢ ({d} : Finset E8Constants.CarrierDirectionRegister.Direction) := by
    ext x
    rcases x with ⟨c, o, dd⟩
    constructor
    · intro h
      have h' : o = true ∧ dd = d := by
        simpa [hS] using h
      simp [h'.1, h'.2.symm]
    · intro h
      have h' : o = true ∧ d = dd := by
        simpa using h
      simpa [hS] using And.intro h'.1 h'.2.symm 
  constructor
  · rw [hprod]
    simp [HadronAction.MesonInventory.ColourState]
  · have himg : S.image Prod.fst =
        (Finset.univ : Finset HadronAction.MesonInventory.ColourState) := by
      ext c
      constructor
      · intro _; exact Finset.mem_univ c
      · intro _
        have hx : ((c, true, d) : KaonConfig) ∈ S := by
          simp [hS]
        exact Finset.mem_image.mpr ⟨((c, true, d) : KaonConfig), hx, rfl⟩
    rw [himg]
    simp [HadronAction.MesonInventory.ColourState]

end HadronAction.KaonExecution
