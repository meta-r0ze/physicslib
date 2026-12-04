import PMFermionConstants.CorrectionsToll

/-!
# Event normalization before physical assembly

The event currency fixes cost(oneEvent)=1, without a microscopic decomposition
of the electron. Adding a positive Toll to a provision already identified as
one complete event makes more than one event. A ratio to 1+T_e is a NEW exchange
rate if those original provisions are already in canonical events.

Reading A is consistent after a named common raw-to-electron calibration;
Reading B needs a named tier-zero exemption from the coupling contract. Neither
follows from the existing currency alone. In particular B contradicts the
all-tier seven-leg contract if that same coupling is required at tier zero.
A unit that already INCLUDES its own Toll needs a proved decomposition, not a
second charge. No normalization, savings or physical electron is selected.

The generation-cone floor rules out an uncompensated positive credit. It
admits full regulation provision plus nonnegative correction. This is NOT the
same account as adding a separately executed lower copy to an upper cone;
NestedAccounting retains the latter ownership model as a conditional audit.
-/
noncomputable section
namespace PMFermionConstants.Corrections
open PMElementaryParticles
open PMConstants.PacketGaugeActions
open PMSubstrate PMSubstrate.E8Values SectorCurrency

/-- [Named calibration for Reading A] Raw provision/Toll totals are expressed
in a primitive scale; one complete electron total defines the event unit. -/
def ElectronNormalization (rawToEvents electronToll : ℝ) : Prop :=
 rawToEvents*(1+electronToll)=OccupancyCost.cost {events := 1}

theorem normalization_exchange {q T : ℝ} (hT : 0≤T) :
 ElectronNormalization q T ↔ q=1/(1+T) := by
 rw [ElectronNormalization,OccupancyCost.cost_oneEvent]
 exact (eq_div_iff (by linarith : 1+T≠0)).symm

def normalizedMass (provision toll electronToll : ℝ) : ℝ :=
 (provision+toll)/(1+electronToll)

theorem ratio_reading {q T P Tf : ℝ} (hT : 0≤T) (h : ElectronNormalization q T) :
 q*(P+Tf)=normalizedMass P Tf T ∧ normalizedMass 1 T T=1 := by
 rw [(normalization_exchange hT).1 h]
 constructor
 · simp [normalizedMass,div_eq_mul_inv,mul_comm]
 · simp [normalizedMass,ne_of_gt (show 0<1+T by linarith)]

theorem extra_toll_conflicts_with_unit {T : ℝ} (hT : 0<T) :
 OccupancyCost.cost {events := 1}+T≠OccupancyCost.cost {events := 1} := by linarith

theorem canonical_event_scale_not_ratio_scale {T : ℝ} (hT : 0<T) :
 ¬ElectronNormalization 1 T := by
 rw [ElectronNormalization,OccupancyCost.cost_oneEvent]
 nlinarith

/-- Reading B is an occupancy/execution exception, not a currency identity. -/
def TierZeroNoCoupling (hasCoupling : ℕ → Prop) : Prop := ¬hasCoupling 0

theorem no_zero_leg_exception_under_identity {channel : Channels} {index : Channels ≃ Fin 16} {hop : ℕ → PMConstants.RegulatoryLabels.Hop}
 {legs : ℕ → Finset PMConstants.RegulatoryLabels.Label} (h : ChannelIsIdentity channel index hop legs) :
 (legs 0).card≠0 := by
 rw [(fermion_legs h 0).2]
 norm_num

/-- The currency accepts any admitted event amount at its corresponding
phase; it does not decide whether a microscopic tier-zero hop exists. -/
theorem currency_does_not_choose_exemption :
 (∃ hasCoupling : ℕ → Prop,TierZeroNoCoupling hasCoupling) ∧
 (∃ hasCoupling : ℕ → Prop,¬TierZeroNoCoupling hasCoupling) ∧
 ∀ x : ℝ,(refreshPhase ⟨x⟩).amount=x := by
 exact ⟨⟨fun _ => False,by simp [TierZeroNoCoupling]⟩,
   ⟨fun _ => True,by simp [TierZeroNoCoupling]⟩,refresh_phase_events⟩

theorem included_toll_requires_split {base T : ℝ}
 (h : base+T=OccupancyCost.cost {events := 1}) : base=1-T := by
 rw [OccupancyCost.cost_oneEvent] at h
 linarith

/-- Added/uncompensated floor: corrections may raise the mass; no bare
positive credit lowers it. This selects no actual correction execution. -/
theorem floor_iff_nonnegative_correction {mass floor : ℝ} :
 floor≤mass ↔ ∃ correction : ℝ,0≤correction ∧ mass=floor+correction := by
 constructor
 · intro h; exact ⟨mass-floor,by linarith,by ring⟩
 · rintro ⟨c,hc,he⟩; linarith

theorem uncompensated_credit_not_floor {mass floor credit : ℝ}
 (hf : floor≤mass) (hc : 0<credit) (hm : mass=floor-credit) : False :=
 Localization.floor_credit_conflict hf hc hm

end PMFermionConstants.Corrections
