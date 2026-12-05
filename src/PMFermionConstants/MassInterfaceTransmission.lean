import PMFermionConstants.SectorCapacity
import PMFermionConstants.ColourRecord
import PersistenceMechanics.ImpedanceMatching
import Mathlib.Analysis.SpecialFunctions.Sqrt
import PMAction.RestorationResponse

/-! Positive-real amplitude transmission and reflected-load reserve. Coupling
readout and dimensional budget conversion are named physical identifications.
Zero reserve derives unit coupling only when the interface is admissible. -/
noncomputable section
namespace PMFermionConstants.MassInterface
open PMElementaryParticles
open PersistenceMechanics PMSubstrate
open ImpedanceMatching

/-- Power-normalized amplitude, not the unnormalized voltage coefficient. -/
def amplitude (source load : ℝ) : ℝ := 2*Real.sqrt (source*load)/(source+load)

theorem amplitude_sq {s l : ℝ} (hs : 0<s) (hl : 0<l) : amplitude s l^2=transmission s l := by
 rw [transmission_formula hs hl]
 unfold amplitude
 rw [div_pow,mul_pow,Real.sq_sqrt (mul_pos hs hl).le]
 ring

theorem amplitude_bounds {s l : ℝ} (hs : 0<s) (hl : 0<l) :
 0<amplitude s l ∧ amplitude s l≤1 := by
 have hp : 0<amplitude s l := div_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 (mul_pos hs hl))) (add_pos hs hl)
 have hb := (transmission_bounds hs hl).2
 rw [← amplitude_sq hs hl] at hb
 exact ⟨hp,by nlinarith⟩

theorem amplitude_one_iff {s l : ℝ} (hs : 0<s) (hl : 0<l) : amplitude s l=1 ↔ s=l := by
 have ha := amplitude_bounds hs hl
 have hsq := amplitude_sq hs hl
 have ht := perfect_matching_iff hs hl
 constructor
 · intro h; have := ht.1 (by rw [←hsq,h]; norm_num); exact this.symm
 · intro h; have := ht.2 h.symm; nlinarith

/-- Link-to-interface readout. A consequence of the response law: see
`coupling_from_response`. It selects no Yukawa value by itself. -/
def CouplingReadout (y source load : ℝ) : Prop := y=amplitude source load

/-- **The coupling is the amplitude that carries the transmitted power.** Rule 3 gives
the transmitted power fraction `T`. Paper II's response scaling (`response_smul`, the
same law `PMConstants.ReflectionCharge.reflected_response` uses for the reflected part)
says a field `y * psi` has `y^2` times the response of `psi`. The mass law `m = y v / sqrt 2`
makes `y` the amplitude factor. So a nonnegative `y` that carries exactly the transmitted
response is `amplitude s l`: `CouplingReadout` is a consequence, not a premise. -/
theorem coupling_from_response {ι : Type*} [Fintype ι] [DecidableEq ι]
 (U : Matrix ι ι ℂ) (ψ : ι → ℂ) {y s l : ℝ} (hs : 0<s) (hl : 0<l) (hy0 : 0≤y)
 (hψ : PMAction.CommonResponse.stateFlag U ψ≠0)
 (hT : PMAction.CommonResponse.stateFlag U ((y:ℂ)•ψ)=transmission s l*PMAction.CommonResponse.stateFlag U ψ) :
 CouplingReadout y s l := by
 rw [PMAction.RestorationResponse.response_smul,Complex.normSq_ofReal] at hT
 have hsq : y*y=transmission s l := mul_right_cancel₀ hψ hT
 have ha := amplitude_bounds hs hl
 have h2 := amplitude_sq hs hl
 have h3 : (y-amplitude s l)*(y+amplitude s l)=0 := by linear_combination hsq-h2
 change y=amplitude s l
 rcases mul_eq_zero.1 h3 with h | h
 · linarith
 · exfalso; linarith [ha.1]

theorem coupling_bounds {y s l : ℝ} (hs : 0<s) (hl : 0<l) (hy : CouplingReadout y s l) :
 0<y ∧ y≤1 ∧ (y=1 ↔ s=l) := by
 change y=amplitude s l at hy
 rw [hy]
 exact ⟨(amplitude_bounds hs hl).1,(amplitude_bounds hs hl).2,amplitude_one_iff hs hl⟩

theorem zero_reserve_unit {P y s l : ℝ} (hP : 0<P) (hs : 0<s) (hl : 0<l)
 (hy : CouplingReadout y s l) (had : Admissible P 0 s l) : s=l ∧ y=1 := by
 have hm := zero_reserve_matched hP hs hl had
 exact ⟨hm.symm,(coupling_bounds hs hl hy).2.2.2 hm.symm⟩

/-- Named physical premise: no resource is reserved for reflected load. -/
def ZeroReserveIdentification (reserve : ℝ) : Prop := reserve=0

theorem zero_reserve_readout {P reserve y s l : ℝ} (hP : 0<P) (hs : 0<s) (hl : 0<l)
 (hy : CouplingReadout y s l) (hz : ZeroReserveIdentification reserve)
 (had : Admissible P reserve s l) : s=l ∧ y=1 := by
 change reserve=0 at hz
 rw [hz] at had
 exact zero_reserve_unit hP hs hl hy had

/-- Interface reserve and hierarchy branch budget are DIFFERENT budgets.
The scalar-link-to-resource conversion remains named; unit coupling is derived. -/
theorem zero_reserve_depth {cost : ℕ → ℝ} {floor budget alpha scale y P reserve s l : ℝ}
 {depth : ℕ} (hlink : SectorCapacity.LinkBudgetIdentification budget alpha scale y)
 (hP : 0<P) (hs : 0<s) (hl : 0<l) (hy : CouplingReadout y s l)
 (hz : ZeroReserveIdentification reserve) (had : Admissible P reserve s l) (hf : 0<floor) (hc : ∀ i<depth,floor≤cost i)
 (hb : ∑ i∈Finset.range depth,cost i≤budget) :
 depth≤SectorCapacity.maxPaidDepth (PMConstants.ElectroweakE8.vev alpha scale/Real.sqrt 2) floor := by
 have hd := SectorCapacity.link_budget_depth hlink hf hc hb
 have hu := (zero_reserve_readout hP hs hl hy hz had).2
 simpa only [hu,one_mul] using hd

theorem admissible_coupling {P B y s l : ℝ} (hP : 0<P) (hs : 0<s) (hl : 0<l)
 (hy : CouplingReadout y s l) : Admissible P B s l ↔ Real.sqrt (1-B/P)≤y := by
 change y=amplitude s l at hy
 rw [Admissible,reflected,admissible_iff_transmission hP]
 rw [Real.sqrt_le_left ((coupling_bounds hs hl hy).1.le),hy,amplitude_sq hs hl]

/-- Any positive amplitude up to one has finite positive impedances. -/
theorem realize_coupling (y : ℝ) (hy : 0<y) (hy1 : y≤1) :
 ∃ s l : ℝ,0<s ∧ 0<l ∧ amplitude s l=y := by
 let r := Real.sqrt (1-y^2)
 have hq : 0≤1-y^2 := by nlinarith
 have hr0 : 0≤r := Real.sqrt_nonneg _
 have hr2 : r^2=1-y^2 := Real.sq_sqrt hq
 have hr1 : r<1 := by nlinarith [sq_pos_of_pos hy]
 refine ⟨1-r,1+r,by linarith,by linarith,?_⟩
 have hsq := amplitude_sq (by linarith : 0<1-r) (by linarith : 0<1+r)
 rw [transmission,realize] at hsq
 have ha := (amplitude_bounds (by linarith : 0<1-r) (by linarith : 0<1+r)).1
 nlinarith

/-- Couplings admissible in the positive-real model with reserve fraction b. -/
def FeasibleCouplings (b : ℝ) : Set ℝ := {y | 0<y ∧ y≤1 ∧ 1-b≤y^2}

theorem least_coupling {b : ℝ} (hb : 0≤b) (hb1 : b<1) :
 IsLeast (FeasibleCouplings b) (Real.sqrt (1-b)) := by
 have hpos : 0<1-b := by linarith
 have hs := Real.sq_sqrt hpos.le
 have hp := Real.sqrt_pos.2 hpos
 refine ⟨⟨hp,?_,hs.ge⟩,?_⟩
 · nlinarith [Real.sqrt_nonneg (1-b)]
 · intro y hy
   exact (Real.sqrt_le_left hy.1.le).2 hy.2.2

theorem least_attained {b : ℝ} (hb : 0≤b) (hb1 : b<1) :
 ∃ s l : ℝ,0<s ∧ 0<l ∧ amplitude s l=Real.sqrt (1-b) ∧ Admissible 1 b s l := by
 have hf := (least_coupling hb hb1).1
 obtain ⟨s,l,hs,hl,ha⟩ := realize_coupling _ hf.1 hf.2.1
 refine ⟨s,l,hs,hl,ha,?_⟩
 apply (admissible_coupling (by norm_num) hs hl (show CouplingReadout _ s l from ha.symm)).2
 simp

theorem no_least_when_full_reserve {b : ℝ} (hb : 1≤b) :
 ¬∃ y,IsLeast (FeasibleCouplings b) y := by
 rintro ⟨y,hy⟩
 have hh : y/2∈FeasibleCouplings b := by
   refine ⟨by linarith [hy.1.1],by linarith [hy.1.2.1],?_⟩
   nlinarith [sq_nonneg (y/2)]
 have := hy.2 hh
 linarith [hy.1.1]

theorem full_reserve_infimum {b : ℝ} (hb : 1≤b) : IsGLB (FeasibleCouplings b) 0 := by
 refine ⟨fun y hy => hy.1.le,?_⟩
 intro z hz
 by_contra hn
 have hz0 : 0<z := lt_of_not_ge hn
 let y := min (z/2) (1/2)
 have hy : y∈FeasibleCouplings b := by
   refine ⟨lt_min (by linarith) (by norm_num),le_trans (min_le_right _ _) (by norm_num),?_⟩
   nlinarith [sq_nonneg y]
 have hzy := hz hy
 have hyz : y<z := lt_of_le_of_lt (min_le_left _ _) (by linarith)
 linarith

/-- Without an upper bound b<=1, arbitrarily small couplings are compatible
with a constant EXCESS reserve. Rule 3 then does not force b to approach one. -/
theorem excess_reserve (b : ℝ) (hb : 1<b) :
 (∀ y : ℝ,0<y → y≤1 → y∈FeasibleCouplings b) ∧
 ¬Filter.Tendsto (fun _ : ℕ => b) Filter.atTop (nhds 1) := by
 constructor
 · intro y hy hy1
   exact ⟨hy,hy1,by nlinarith [sq_nonneg y]⟩
 · intro h
   have he : b=1 := tendsto_nhds_unique tendsto_const_nhds h
   linarith

/-- Vanishing coupling requires at least the full incident reserve. Only with
b<=1 does it force b->1; larger reserve fractions are not excluded by Rule 3. -/
theorem reserve_deficit_bound {b y : ℝ} (hy : y∈FeasibleCouplings b) (hb1 : b≤1) :
 |b-1|≤y^2 := by
 rw [abs_of_nonpos (by linarith : b-1≤0)]
 linarith [hy.2.2]

theorem vanishing_coupling_reserve {y b : ℕ → ℝ}
 (hf : ∀ n,y n∈FeasibleCouplings (b n)) (hb : ∀ n,b n≤1)
 (hy : Filter.Tendsto y Filter.atTop (nhds 0)) : Filter.Tendsto b Filter.atTop (nhds 1) := by
 have hs : Filter.Tendsto (fun n => |b n-1|) Filter.atTop (nhds 0) := by
   apply squeeze_zero (fun _ => abs_nonneg _) (fun n => reserve_deficit_bound (hf n) (hb n))
   simpa using hy.pow 2
 exact (tendsto_iff_dist_tendsto_zero).2 (by simpa [Real.dist_eq] using hs)

/-- Named allocation: subtract committed, retention-weighted record correction
from the offered Margin budget. Spending the same provision twice is forbidden. -/
def MarginReserveIdentification (reserve offered retention tau price W R : ℝ) : Prop :=
 reserve+retention*SectorMargin.refreshCost tau price W R=offered

theorem reserve_from_margin {reserve offered retention tau price W R P : ℝ}
 (h : MarginReserveIdentification reserve offered retention tau price W R) :
 reserve/P=(offered-retention*(tau*price*W/R))/P := by
 change reserve+retention*SectorMargin.refreshCost tau price W R=offered at h
 rw [SectorMargin.refresh_cost_eq] at h
 congr 1
 linarith

theorem coupling_from_margin {P reserve offered retention tau price W R y s l : ℝ}
 (hP : 0<P) (hs : 0<s) (hl : 0<l) (hy : CouplingReadout y s l)
 (hm : MarginReserveIdentification reserve offered retention tau price W R)
 (ha : Admissible P reserve s l) :
 Real.sqrt (1-(offered-retention*(tau*price*W/R))/P)≤y := by
 have h := (admissible_coupling hP hs hl hy).1 ha
 rw [reserve_from_margin hm] at h
 exact h

theorem spent_margin_zero_reserve {reserve offered spent : ℝ} (ha : reserve+spent≤offered)
 (hspent : offered=spent) (hr : 0≤reserve) : reserve=0 := by linarith

/-- Optional retained-weight identification from B, with no rate cutoff. -/
def RetentionIdentification (weight Gamma refreshRate : ℝ) : Prop :=
 weight=PersistenceMechanics.Rates.survive Gamma (1/refreshRate)

theorem retention_is_weight {weight Gamma r : ℝ} (hi : RetentionIdentification weight Gamma r)
 (hG : 0<Gamma) (hr : 0<r) : 0<weight ∧ weight<1 := by
 change weight=Rates.survive Gamma (1/r) at hi
 rw [hi]
 exact ColourRecord.survival_not_binary Gamma r hG hr

end PMFermionConstants.MassInterface
