import PMFermionConstants.SectorMap
import PersistenceMechanics.MinimumMargin

/-!
# Sector Margin: priced robust correction of the retained record

Rule 2 counts metadata states, not noise, viable radius or maintenance ticks.
MinimumMargin supplies the ADDITIONAL dynamic model: zero initial deviation,
all histories bounded by W per model tick, scalar gain 0<g<=1, closed viable
radius R. For 0<W<=R and positive correction price p, the cheapest gain is
W/R, the bound saturates, and per-tick cost is p*W/R. Refresh cost multiplies
by supplied model ticks per refresh tau; identifying tau with Delta is named.
The gain-as-paid-rate and common-unit pricing are application contracts.

Independent remainder coordinates need k^N joint metadata states; a shared
remainder needs k. This does not imply either N physical memories or a noise
rate. Componentwise independent correction with additive per-record pricing
costs N margins. Identical disturbance histories, initialization and gains
admit one shared correction state and one charge for N>0 users. Independence
alone does not price N operations: a coupled implementation has to be priced
by its own contract. Zero disturbance permits zero correction; information
capacity alone therefore supplies no positive correction-cost floor.

The vacuum marginTerm may be identified with a per-correction price by an
EXPLICIT substrate price identification. It supplies neither W nor R nor the
physical clock. RecordEncoding's finite packet fibre count is available only
when that actual record is identified with the sector's coarse description.

The partial ledger keeps SectorCapacity's SAME named baseline and provision,
then subtracts actual shared reference cost and adds positive correction cost.
The baseline must already include standalone reference provision; the fresh
cost identity shows that no parent-owned reference is paid again. No other
pillar, particle ledger amount or comparison is introduced.
-/
noncomputable section
namespace PMFermionConstants.SectorMargin
open PMElementaryParticles
open Finset PersistenceMechanics PMSubstrate

/-- Supplied model-clock duration per refresh; all prices use the same units. -/
def refreshCost (tau price W R : ℝ) : ℝ :=
 tau*MinimumMargin.correctionCost price (MinimumMargin.optimalGain W R)

theorem refresh_cost_eq (tau price W R : ℝ) : refreshCost tau price W R=tau*price*W/R := by
 unfold refreshCost MinimumMargin.correctionCost MinimumMargin.optimalGain OperationalClock.demand
 ring

theorem cheapest_record (W R price : ℝ) (hW : 0<W) (hWR : W≤R) (hp : 0<price) :
 MinimumMargin.Admissible W R (W/R) ∧ MinimumMargin.Minimizes W R price (W/R) :=
 ⟨MinimumMargin.optimum_admissible W R hW hWR,
 (MinimumMargin.minimum_iff W R price _ hW hWR hp).2 rfl⟩

theorem cheapest_gain_saturates (W R price gain : ℝ) (hW : 0<W) (hWR : W≤R)
 (hp : 0<price) (hc : MinimumMargin.Minimizes W R price gain) : gain=W/R ∧ W/gain=R :=
 ⟨(MinimumMargin.minimum_iff W R price gain hW hWR hp).1 hc,
 MinimumMargin.cheapest_saturates W R price gain hW hWR hp hc⟩

theorem persistence_criterion (W R gain : ℝ) (hW : 0<W) (hg : 0<gain) (hg1 : gain≤1) :
 MinimumMargin.Persistent W R gain ↔ W/gain≤R :=
 MinimumMargin.persistent_iff W R gain hW hg hg1

theorem cost_positive {tau price W R : ℝ} (ht : 0<tau) (hp : 0<price)
 (hW : 0<W) (hR : 0<R) : 0<refreshCost tau price W R := by
 rw [refresh_cost_eq]; positivity

theorem cost_decreases_radius {tau price W R S : ℝ} (ht : 0<tau) (hp : 0<price)
 (hW : 0<W) (hR : 0<R) (hRS : R<S) : refreshCost tau price W S<refreshCost tau price W R := by
 rw [refresh_cost_eq,refresh_cost_eq]
 exact div_lt_div_of_pos_left (mul_pos (mul_pos ht hp) hW) hR hRS

/-- Each coarse label with k admitted remainders needs at least k metadata
states. No correction disturbance or price follows from the state count. -/
theorem record_floor {Q M : Type*} [Fintype M] (remainders : ℕ) (q : Q)
 (metadata : Q × Fin remainders → M)
 (hi : Function.Injective (ReversibleEncoding.encode Prod.fst metadata)) :
 remainders≤Fintype.card M := ReversibleEncoding.remainder_capacity remainders q metadata hi

theorem independent_remainder_floor {Q M : Type*} [Fintype M] (N remainders : ℕ) (q : Q)
 (metadata : Q × (Fin N → Fin remainders) → M)
 (hi : Function.Injective (ReversibleEncoding.encode Prod.fst metadata)) :
 remainders^N≤Fintype.card M := by
 have hinj : Function.Injective (fun r : Fin N → Fin remainders => metadata (q,r)) := by
   intro r s h
   exact congrArg Prod.snd ((ReversibleEncoding.encode_injective_iff _ _).1 hi (q,r) (q,s) rfl h)
 simpa using Fintype.card_le_of_injective _ hinj

/-- N>0 records with exactly one COMMON remainder have only k states,
not k^N. This is a correlated-record identification, not a free compression. -/
theorem shared_remainder_count (N remainders : ℕ) (hN : 0<N) :
 ((univ : Finset (Fin remainders)).image fun r => fun _ : Fin N => r).card=remainders := by
 classical
 rw [card_image_of_injective _ (fun a b h => congrFun h ⟨0,hN⟩),card_univ,Fintype.card_fin]

/-- Existing concrete packet adapter, conditional on choosing labelRecord as
this sector's coarse record. No identification of all sectors is made. -/
theorem packet_record_floor (M : Type*) [Fintype M]
 (metadata : PMConstants.PacketGaugeActions.Channels → M)
 (hi : Function.Injective (ReversibleEncoding.encode
   PMElementaryParticles.HeavyFlipControl.labelRecord metadata)) : 6≤Fintype.card M :=
 RecordEncoding.metadata_lower_bound M metadata hi

/-- Shared common-mode disturbances with the same initialization and gain
have one response history, whatever the number of subscribers. -/
theorem shared_correction (N : ℕ) (W R gain : ℝ) (hp : MinimumMargin.Persistent W R gain)
 (w : ℕ → ℝ) (hw : ∀ t,|w t|≤W) :
 ∀ _i : Fin N, ∀ t, |MinimumMargin.response gain w t|≤R := fun _ => hp w hw

/-- Each independent component has its own admitted history and correction.
The pricing below is ADDITIVE per component, not derived from independence. -/
theorem independent_corrections (N : ℕ) (W R gain : ℝ) (hp : MinimumMargin.Persistent W R gain)
 (w : Fin N → ℕ → ℝ) (hw : ∀ i t,|w i t|≤W) :
 ∀ i t, |MinimumMargin.response gain (w i) t|≤R := fun i => hp (w i) (hw i)

/-- Independent histories cannot in general be replaced by one common state. -/
theorem independent_not_common (W gain : ℝ) (hW : 0<W) :
 ∃ w : Fin 2 → ℕ → ℝ, (∀ i t,|w i t|≤W) ∧
 MinimumMargin.response gain (w 0) 1≠MinimumMargin.response gain (w 1) 1 := by
 refine ⟨fun i _ => if i=0 then W else -W,?_,?_⟩
 · intro i t; dsimp only; split_ifs <;> simp [abs_of_pos hW]
 · simp [MinimumMargin.response]; linarith

/-- N independent paid correction channels versus one shared channel. The
parent must actually maintain that common channel; reads are not priced here. -/
theorem correction_bills (N : ℕ) (_hN : 0<N) (tau price W R : ℝ) :
 (∑ _ : Fin N,refreshCost tau price W R)=(N:ℝ)*refreshCost tau price W R ∧
 (∑ _ : Unit,refreshCost tau price W R)=refreshCost tau price W R := by simp

/-- Independent, additively priced correction channels are minimized
componentwise. A coupled/shared implementation requires its own pricing law. -/
theorem independent_minimum (N : ℕ) (tau price W R : ℝ) (ht : 0≤tau)
 (hp : 0<price) (hW : 0<W) (hWR : W≤R) (gain : Fin N → ℝ)
 (hg : ∀ i,MinimumMargin.Admissible W R (gain i)) :
 (N:ℝ)*refreshCost tau price W R≤∑ i,tau*MinimumMargin.correctionCost price (gain i) := by
 have hopt := (cheapest_record W R price hW hWR hp).2
 have h := sum_le_sum (fun i (_ : i∈(univ : Finset (Fin N))) =>
   mul_le_mul_of_nonneg_left (hopt.2 (gain i) (hg i)) ht)
 simpa [refreshCost,MinimumMargin.optimalGain] using h

/-- With no disturbance, retaining distinctions does not force a positive
maintenance rate. This is outside MinimumMargin's W>0, positive-gain regime. -/
theorem zero_disturbance (R : ℝ) (hR : 0≤R) (price : ℝ) :
 MinimumMargin.Persistent 0 R 0 ∧ MinimumMargin.correctionCost price 0=0 := by
 constructor
 · intro w hw t
   have hz : ∀ t,w t=0 := fun t => abs_nonpos_iff.1 (hw t)
   have hr : ∀ t,MinimumMargin.response 0 w t=0 := by
     intro n; induction n with
     | zero => rfl
     | succ n ih => simp [MinimumMargin.response,ih,hz]
   simpa [hr] using hR
 · simp [MinimumMargin.correctionCost,OperationalClock.demand]

/-- Optional named clock identification; the model need not be a walk tick. -/
def RefreshTickIdentification (tau : ℝ) : Prop := tau=(E8Values.Delta:ℝ)

/-- Substrate Margin price for a record: PM-1 states Margin for a localized
defect, and a record is one. It is a price, not a disturbance or viable radius. The vacuum scalar by itself supplies no correction model. -/
def VacuumMarginPriceIdentification (price : ℝ) : Prop := price=marginTerm baseline

theorem vacuum_price_positive {price : ℝ} (hv : VacuumMarginPriceIdentification price) : 0<price := by
 change price=marginTerm baseline at hv
 rw [hv]
 norm_num [marginTerm,baseline,Parameters.embeddingLoad,Parameters.intrinsicLoad]

/-- A priced robust correction is a provision, using the same constructor as
Capacity. A gain-as-rate, clock and per-channel pricing contract are inputs. -/
def marginEntry (tau price W R : ℝ) (ht : 0<tau) (hp : 0<price) (hW : 0<W) (hWR : W≤R) :
 LedgerSigns.Entry := SectorCapacity.provisionEntry (refreshCost tau price W R)
   (cost_positive ht hp hW (hW.trans_le hWR)).le

theorem margin_provision (tau price W R : ℝ) (ht : 0<tau) (hp : 0<price) (hW : 0<W) (hWR : W≤R) :
 (marginEntry tau price W R ht hp hW hWR).net=
 LedgerSigns.Role.signed .provision (tau*price*W/R) := by
 simp [marginEntry,SectorCapacity.provisionEntry,LedgerSigns.Entry.net,LedgerSigns.Role.signed,refresh_cost_eq]

/-- Three entries on SectorCapacity's same baseline: Capacity provision,
Map sharing credit, Margin correction provision. Baseline reference admission
is supplied separately in ledger_fresh below. -/
def recordLedger {α : Type*} [DecidableEq α] (c : SectorMap.ReferenceCost α)
 (sector parent : Finset α) (baselineName : String) (base capacity margin : ℝ)
 (hb : 0≤base) (hc : 0≤capacity) (hm : 0≤margin) : LedgerSigns.Ledger (Fin 3) where
 baselineName := baselineName
 baseline := base
 baseline_nonneg := hb
 entry := ![SectorCapacity.provisionEntry capacity hc,c.mapEntry sector parent,
   SectorCapacity.provisionEntry margin hm]

theorem record_ledger_value {α : Type*} [DecidableEq α] (c : SectorMap.ReferenceCost α)
 (sector parent : Finset α) (name : String) (base capacity margin : ℝ)
 (hb : 0≤base) (hc : 0≤capacity) (hm : 0≤margin) :
 (recordLedger c sector parent name base capacity margin hb hc hm).value=
 (SectorCapacity.capacityLedger name base capacity hb hc).value-c.value (sector∩parent)+margin := by
 simp [recordLedger,LedgerSigns.Ledger.value,SectorCapacity.capacityLedger,
   SectorCapacity.provisionEntry,SectorMap.ReferenceCost.mapEntry,Fin.sum_univ_three]
 ring

/-- [Named baseline admission] The unshared baseline already provisions the
sector's references. Only the fresh remainder survives the Map credit. -/
theorem ledger_fresh {α : Type*} [DecidableEq α] (c : SectorMap.ReferenceCost α)
 (sector parent : Finset α) (name : String) (base other capacity margin : ℝ)
 (hb : 0≤base) (hc : 0≤capacity) (hm : 0≤margin)
 (hbase : base=other+c.value sector) :
 (recordLedger c sector parent name base capacity margin hb hc hm).value=
 other+capacity+c.value (sector\parent)+margin := by
 rw [record_ledger_value,SectorCapacity.capacity_ledger_value,hbase,c.fresh_cost sector parent]
 ring

/-- Actual optimal correction pricing in the same partial ledger. -/
theorem corrected_ledger {α : Type*} [DecidableEq α] (c : SectorMap.ReferenceCost α)
 (sector parent : Finset α) (name : String) (base capacity tau price W R : ℝ)
 (hb : 0≤base) (hc : 0≤capacity) (ht : 0<tau) (hp : 0<price) (hW : 0<W) (hWR : W≤R) :
 (recordLedger c sector parent name base capacity (refreshCost tau price W R)
   hb hc (cost_positive ht hp hW (hW.trans_le hWR)).le).value=
 (SectorCapacity.capacityLedger name base capacity hb hc).value-c.value (sector∩parent)+tau*price*W/R := by
 rw [record_ledger_value,refresh_cost_eq]

/-- No negative primitive expenditure after the standalone reference baseline
and its nonnegative other provision are admitted. -/
theorem ledger_nonnegative {α : Type*} [DecidableEq α] (c : SectorMap.ReferenceCost α)
 (sector parent : Finset α) (name : String) (base other capacity margin : ℝ)
 (hb : 0≤base) (hc : 0≤capacity) (hm : 0≤margin) (ho : 0≤other)
 (hbase : base=other+c.value sector) :
 0≤(recordLedger c sector parent name base capacity margin hb hc hm).value := by
 rw [ledger_fresh c sector parent name base other capacity margin hb hc hm hbase]
 linarith [c.nonneg (sector\parent)]

end PMFermionConstants.SectorMargin
