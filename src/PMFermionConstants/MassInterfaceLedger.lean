import PMFermionConstants.MassInterfaceCavity

/-!
# Subsystem C resource ledger on the existing baseline

Coherent amplitudes are not expenditure. Toll prices repeated reflected-load
handling. Its initial load and real return PRICE/LOAD ratio must be identified;
neither is automatically the round-trip AMPLITUDE nor a physical node-leg count.
The a/(1-a) specialization is proved in MassInterfaceCavity without fixing a.

Protocol keeps supplied coordination expenditures and ACTUAL baseline-relative
savings separately. Coherence of a geometric sum alone supplies no paid work,
removed transitions or negative cost. Those execution/ownership inputs remain.

Margin is allocated reserve. If Toll spends from it, charging Toll plus the
whole reserve double-books the same resource. Here Toll is the paid draw and
Margin the remaining reserve; their sum is exactly the allocated budget.
The total-series draw bound is an extra budget admission: a single-pass Rule 3
bound does not price every bounce or leg. A common exchange rate to the prior
ledger's currency is still named, as is retention weight (not a cutoff).
No values, masses, tier sets, coupling targets or physical leg counts are chosen.
-/
noncomputable section
namespace PMFermionConstants.MassInterface
open PMElementaryParticles
open PersistenceMechanics

/-- Handling load over L admitted legs, including the initial reflected load.
Price calibration can be included in first; the return ratio is independent. -/
def leakDraw (legs : ℕ) (first a : ℝ) : ℝ := (legs:ℝ)*first/(1-a)

theorem leak_draw_series (legs : ℕ) (first a : ℝ) (ha : |a|<1) :
 (∑ _ : Fin legs,∑' n : ℕ,first*a^n)=leakDraw legs first a := by
 have hh := (hasSum_geometric_of_abs_lt_one ha).mul_left first
 have ht : (∑' n : ℕ,first*a^n)=first/(1-a) := by simpa [div_eq_mul_inv] using hh.tsum_eq
 rw [ht]
 simp [leakDraw,mul_div_assoc]

theorem leak_draw_nonneg {legs : ℕ} {first a : ℝ} (hf : 0≤first) (ha1 : a<1) :
 0≤leakDraw legs first a := by
 unfold leakDraw
 exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hf) (by linarith)

/-- A reserve exactly covering the first pass need not cover repeated
handling: every positive return ratio increases the one-leg total. -/
theorem first_pass_not_full_series {first a : ℝ} (hf : 0<first) (ha : 0<a) (ha1 : a<1) :
 first<leakDraw 1 first a := by
 simp only [leakDraw,Nat.cast_one,one_mul]
 apply (lt_div_iff₀ (by linarith : 0<1-a)).2
 nlinarith [mul_pos hf ha]

/-- Optional first-return price identification, not a new impedance law. -/
def ReflectedPriceIdentification (first price incident source load : ℝ) : Prop :=
 first=price*(incident*(ImpedanceMatching.reflection source load)^2)

theorem priced_load_conservation (price incident source load : ℝ) :
 price*(incident*(ImpedanceMatching.reflection source load)^2)+
 price*(incident*ImpedanceMatching.transmission source load)=price*incident := by
 have h := congrArg (fun x : ℝ => price*x) (ImpedanceMatching.ledger source load incident)
 simpa [mul_add] using h

/-- Named execution/ownership identification: coherence work is priced, and
only a supplied subset of baseline operations counts as actual savings. -/
def CoordinationPricingIdentification {Op : Type*} [DecidableEq Op]
 (c : PMFermionConstants.SectorMap.ReferenceCost Op) (work removed baseline : Finset Op)
 (coordination saved : ℝ) : Prop :=
 coordination=c.value work ∧ saved=c.value removed ∧ removed⊆baseline

theorem coordination_price_bounds {Op : Type*} [DecidableEq Op]
 (c : PMFermionConstants.SectorMap.ReferenceCost Op) (work removed baseline : Finset Op)
 {coordination saved : ℝ} (hi : CoordinationPricingIdentification c work removed baseline coordination saved) :
 0≤coordination ∧ 0≤saved ∧ saved≤c.value baseline := by
 rcases hi with ⟨rfl,rfl,hsub⟩
 exact ⟨c.nonneg _,c.nonneg _,c.mono hsub⟩

/-- Retention and common exchange rate scale the whole C accounting. Any
actual savings must already occur in the named baseline's transition account. -/
def protocolEntry (weight exchange coordination saved : ℝ)
 (hw : 0≤weight) (he : 0≤exchange) (hc : 0≤coordination) (hs : 0≤saved) : LedgerSigns.Entry :=
 ⟨weight*exchange*coordination,weight*exchange*saved,
   mul_nonneg (mul_nonneg hw he) hc,mul_nonneg (mul_nonneg hw he) hs⟩

def tollEntry (weight exchange : ℝ) (legs : ℕ) (first a : ℝ)
 (hw : 0≤weight) (he : 0≤exchange) (hf : 0≤first) (ha1 : a<1) : LedgerSigns.Entry :=
 SectorCapacity.provisionEntry (weight*exchange*leakDraw legs first a)
   (mul_nonneg (mul_nonneg hw he) (leak_draw_nonneg hf ha1))

def reserveEntry (weight exchange reserve : ℝ) (legs : ℕ) (first a : ℝ)
 (hw : 0≤weight) (he : 0≤exchange) (hdraw : leakDraw legs first a≤reserve) : LedgerSigns.Entry :=
 SectorCapacity.provisionEntry (weight*exchange*(reserve-leakDraw legs first a))
   (mul_nonneg (mul_nonneg hw he) (sub_nonneg.2 hdraw))

/-- Retain the supplied ledger's EXACT baseline and entries. The base may be
SectorCapacity.capacityLedger or ColourRecord.ledger; neither is repriced. -/
def interfaceLedger {ι : Type*} [Fintype ι] (base : LedgerSigns.Ledger ι)
 (toll protocol margin : LedgerSigns.Entry) : LedgerSigns.Ledger (ι ⊕ Fin 3) where
 baselineName := base.baselineName
 baseline := base.baseline
 baseline_nonneg := base.baseline_nonneg
 entry := Sum.elim base.entry (![toll,protocol,margin] : Fin 3 → LedgerSigns.Entry)

theorem interface_ledger_value {ι : Type*} [Fintype ι] (base : LedgerSigns.Ledger ι)
 (toll protocol margin : LedgerSigns.Entry) :
 (interfaceLedger base toll protocol margin).value=base.value+toll.net+protocol.net+margin.net := by
 simp [interfaceLedger,LedgerSigns.Ledger.value,LedgerSigns.Entry.net,Fintype.sum_sum_type,Fin.sum_univ_three]
 ring

/-- The same reserve pays the draw AND unused Margin once. Protocol's actual
coordination/saving bill is separate. No reserve is silently spent twice. -/
theorem priced_interface_value {ι : Type*} [Fintype ι] (base : LedgerSigns.Ledger ι)
 (weight exchange reserve coordination saved : ℝ) (legs : ℕ) (first a : ℝ)
 (hw : 0≤weight) (he : 0≤exchange) (hf : 0≤first) (ha1 : a<1)
 (hc : 0≤coordination) (hs : 0≤saved) (hdraw : leakDraw legs first a≤reserve) :
 (interfaceLedger base (tollEntry weight exchange legs first a hw he hf ha1)
   (protocolEntry weight exchange coordination saved hw he hc hs)
   (reserveEntry weight exchange reserve legs first a hw he hdraw)).value=
 base.value+weight*exchange*(reserve+coordination-saved) := by
 rw [interface_ledger_value]
 simp only [tollEntry,protocolEntry,reserveEntry,SectorCapacity.provisionEntry,LedgerSigns.Entry.net]
 ring

/-- A reserve fraction is a resource allocation, not an independent duplicate
charge. The offered reserve itself needs the common-currency budget admission. -/
theorem reserve_fraction_budget (incident reserve : ℝ) (hp : incident≠0) :
 incident*(reserve/incident)=reserve := by field_simp

theorem weighted_margin_balance {reserve offered retention tau price W R : ℝ}
 (h : MarginReserveIdentification reserve offered retention tau price W R) (weight : ℝ) :
 weight*reserve+weight*retention*SectorMargin.refreshCost tau price W R=weight*offered := by
 change reserve+retention*SectorMargin.refreshCost tau price W R=offered at h
 rw [← h]
 ring

end PMFermionConstants.MassInterface
