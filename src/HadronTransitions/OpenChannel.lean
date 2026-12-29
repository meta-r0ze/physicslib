import E8Transitions.OpenOrClosed
import HadronConstants.CompositeMasses

/-!
# The neutron with its way out in the update

`NeutronTransition.built` has the neutron without its channel to `p e ν̄`, and so it lasts. Here the channel is in the update. The world is one state, the nucleon at rest, with three products of any momenta that sum to zero. The nucleon goes over to them and back, in one pulse (`E8Transitions.OpenOrClosed`).

**The bill of the products** (`bill`). `q` is the size of the momenta, and a direction says how it is split: `q u` for the electron, `q w` for the neutrino and `−q (u + w)` for the nucleon. The bill rises with `q` (`rises`), and at `q = 0` it is the two masses.

| | Proton | Neutron |
| --- | --- | --- |
| Its products | `n e⁺ ν` cost more than it (`proton_closed`) | `p e ν̄` cost less than it (`neutron_open`) |
| Is there a held state? | **Yes, for each strength** (`proton_held`) | **No, at no rate below the top of the band** (`neutron_not_held`), if the coupling is weak enough and not zero |
| What of it goes? | Its overlap with the held state never fades | A part of it goes off as `p e ν̄` and never comes back (`neutron_leaves`) |

So the same update holds the one and not the other. What tells them apart is not the force, but whether there is a product with the same bill.

**In a whole that makes the proton dearer the neutron is held** (`kept_in_a_whole`): it is enough that the proton costs more there by what the neutron has to spare. This is the case of a nucleus, with the shift as an input.

**Limits.**
* The nucleon is one state at rest, and its inside is not in the update. The coupling is one number `f` for all momenta (a contact), with the weight `q⁵` of three-body momenta. The spins are left out.
* Momenta go up to `hi`. At the top of this band a state may be held, which is of the cut and not of the neutron. "Weak enough" depends on `hi` and is not worked out for the real `f`.
* The neutron's half-life is not here. That there is no held state does not say how fast it goes, and that all of it goes is not proved.
* The masses are the rows of HadronConstants, and the moving bill `√(m² + p²)` is that of smooth space.
-/

noncomputable section
namespace HadronTransitions.OpenChannel
open Filter Topology MeasureTheory E8Transitions.OutForGood E8Transitions.InSpace E8Transitions.OpenOrClosed HadronConstants

/-! ## The bill of three products -/

/-- How the momenta are split: the electron has `u` and the neutrino `w`. -/
abbrev Split := Metric.sphere (0 : (Fin 3 → ℝ) × (Fin 3 → ℝ)) 1

instance : CompactSpace Split := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)

/-- The square of a momentum. -/
def sq (u : Fin 3 → ℝ) : ℝ := ∑ i, u i ^ 2

theorem sq_nonneg' (u : Fin 3 → ℝ) : 0 ≤ sq u := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sq_zero {u : Fin 3 → ℝ} (h : sq u = 0) : u = 0 := by
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (u i)).1 h i (Finset.mem_univ i)
  exact pow_eq_zero_iff two_ne_zero |>.1 this

@[fun_prop] theorem sq_continuous : Continuous sq := by unfold sq; fun_prop

/-- One mass `m` with the momentum `q √s`. -/
def moving (m s q : ℝ) : ℝ := Real.sqrt (m ^ 2 + q ^ 2 * s)

/-- The parts of a split: nucleon, electron, neutrino. -/
def sN (p : Split) : ℝ := sq (p.1.1 + p.1.2)
def sE (p : Split) : ℝ := sq p.1.1
def sV (p : Split) : ℝ := Real.sqrt (sq p.1.2)

/-- **The bill** of a nucleon of the mass `M`, an electron or positron of the mass `m`, and a neutrino. -/
def bill (M m q : ℝ) (p : Split) : ℝ := moving M (sN p) q + moving m (sE p) q + q * sV p

theorem sN_nonneg (p : Split) : 0 ≤ sN p := sq_nonneg' _
theorem sE_nonneg (p : Split) : 0 ≤ sE p := sq_nonneg' _
theorem sV_nonneg (p : Split) : 0 ≤ sV p := Real.sqrt_nonneg _

@[fun_prop] theorem sN_continuous : Continuous sN := by unfold sN; fun_prop
@[fun_prop] theorem sE_continuous : Continuous sE := by unfold sE; fun_prop
@[fun_prop] theorem sV_continuous : Continuous sV := by unfold sV; fun_prop

/-- Someone moves. -/
theorem some_move (p : Split) : 0 < sE p + sV p := by
  by_contra h
  have a := sE_nonneg p
  have b := sV_nonneg p
  have a0 : sE p = 0 := by linarith
  have b0 : sV p = 0 := by linarith
  have u0 : p.1.1 = 0 := sq_zero a0
  have w0 : p.1.2 = 0 := sq_zero ((Real.sqrt_eq_zero (sq_nonneg' _)).1 b0)
  have n : ‖p.1‖ = 1 := by simp
  rw [show p.1 = 0 from Prod.ext u0 w0, norm_zero] at n
  exact zero_ne_one n

section slopes
variable {m : ℝ} (hm : 0 < m)
include hm

theorem in_pos {s : ℝ} (hs : 0 ≤ s) (q : ℝ) : 0 < m ^ 2 + q ^ 2 * s := by positivity
theorem moving_pos {s : ℝ} (hs : 0 ≤ s) (q : ℝ) : 0 < moving m s q := Real.sqrt_pos.2 (in_pos hm hs q)
theorem moving_sq {s : ℝ} (hs : 0 ≤ s) (q : ℝ) : moving m s q ^ 2 = m ^ 2 + q ^ 2 * s := Real.sq_sqrt (in_pos hm hs q).le

theorem slope1 {s : ℝ} (hs : 0 ≤ s) (q : ℝ) : HasDerivAt (moving m s) (q * s / moving m s q) q := by
  have a : HasDerivAt (fun q : ℝ => m ^ 2 + q ^ 2 * s) (2 * q * s) q := (((hasDerivAt_pow 2 q).mul_const s).const_add (m ^ 2)).congr_deriv (by norm_num)
  refine (a.sqrt (in_pos hm hs q).ne').congr_deriv ?_
  change 2 * q * s / (2 * moving m s q) = _
  rw [mul_assoc, mul_div_mul_left _ _ two_ne_zero]

theorem slope2 {s : ℝ} (hs : 0 ≤ s) (q : ℝ) : HasDerivAt (fun q => q * s / moving m s q) (m ^ 2 * s / moving m s q ^ 3) q := by
  have n := (moving_pos hm hs q).ne'
  refine (((hasDerivAt_id q).mul_const s).div (slope1 hm hs q) n).congr_deriv ?_
  have := moving_sq hm hs q
  simp only [id]
  field_simp
  linear_combination s * this

theorem slope3 {s : ℝ} (hs : 0 ≤ s) (q : ℝ) : HasDerivAt (fun q => m ^ 2 * s / moving m s q ^ 3) (-(3 * m ^ 2 * s ^ 2 * q) / moving m s q ^ 5) q := by
  have n := (moving_pos hm hs q).ne'
  refine ((hasDerivAt_const q (m ^ 2 * s)).div ((slope1 hm hs q).pow 3) (pow_ne_zero 3 n)).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, Pi.pow_apply]
  field_simp
  ring
end slopes

@[fun_prop] theorem moving_continuous (m : ℝ) {Z : Type*} [TopologicalSpace Z] {s q : Z → ℝ} (cs : Continuous s) (cq : Continuous q) : Continuous fun z => moving m (s z) (q z) := by unfold moving; fun_prop

/-- The slope of the bill, and the next two. -/
def slope (M m q : ℝ) (p : Split) : ℝ := q * sN p / moving M (sN p) q + q * sE p / moving m (sE p) q + sV p
def slope' (M m q : ℝ) (p : Split) : ℝ := M ^ 2 * sN p / moving M (sN p) q ^ 3 + m ^ 2 * sE p / moving m (sE p) q ^ 3
def slope'' (M m q : ℝ) (p : Split) : ℝ := -(3 * M ^ 2 * sN p ^ 2 * q) / moving M (sN p) q ^ 5 + -(3 * m ^ 2 * sE p ^ 2 * q) / moving m (sE p) q ^ 5

section bill
variable {M m : ℝ} (hM : 0 < M) (hm : 0 < m)

theorem bill_continuous (M m : ℝ) : Continuous fun z : ℝ × Split => bill M m z.1 z.2 := by unfold bill; fun_prop

theorem bill_rest (hM : 0 < M) (hm : 0 < m) (p : Split) : bill M m 0 p = M + m := by simp [bill, moving, Real.sqrt_sq hM.le, Real.sqrt_sq hm.le]

include hM hm

theorem bill_slope (p : Split) (q : ℝ) : HasDerivAt (fun q => bill M m q p) (slope M m q p) q :=
  (((slope1 hM (sN_nonneg p) q).add (slope1 hm (sE_nonneg p) q)).add ((hasDerivAt_id q).mul_const (sV p))).congr_deriv (by rw [slope, one_mul])

theorem slope_slope (p : Split) (q : ℝ) : HasDerivAt (fun q => slope M m q p) (slope' M m q p) q := ((slope2 hM (sN_nonneg p) q).add (slope2 hm (sE_nonneg p) q)).add_const _

theorem slope_slope' (p : Split) (q : ℝ) : HasDerivAt (fun q => slope' M m q p) (slope'' M m q p) q := (slope3 hM (sN_nonneg p) q).add (slope3 hm (sE_nonneg p) q)

theorem slopes_continuous : (Continuous fun z : ℝ × Split => slope M m z.1 z.2) ∧ (Continuous fun z : ℝ × Split => slope' M m z.1 z.2) ∧ Continuous fun z : ℝ × Split => slope'' M m z.1 z.2 := by
  have a : ∀ z : ℝ × Split, moving M (sN z.2) z.1 ≠ 0 := fun z => (moving_pos hM (sN_nonneg _) _).ne'
  have b : ∀ z : ℝ × Split, moving m (sE z.2) z.1 ≠ 0 := fun z => (moving_pos hm (sE_nonneg _) _).ne'
  unfold slope slope' slope''
  refine ⟨((Continuous.div (by fun_prop) (by fun_prop) a).add (Continuous.div (by fun_prop) (by fun_prop) b)).add (by fun_prop),
    (Continuous.div (by fun_prop) (by fun_prop) fun z => pow_ne_zero 3 (a z)).add (Continuous.div (by fun_prop) (by fun_prop) fun z => pow_ne_zero 3 (b z)),
    (Continuous.div (by fun_prop) (by fun_prop) fun z => pow_ne_zero 5 (a z)).add (Continuous.div (by fun_prop) (by fun_prop) fun z => pow_ne_zero 5 (b z))⟩

/-- **The bill rises with the size of the momenta.** -/
theorem rises {q : ℝ} (hq : 0 < q) (p : Split) : 0 < slope M m q p := by
  have a := sN_nonneg p; have b := sE_nonneg p; have c := sV_nonneg p; have d := some_move p
  have A := moving_pos hM a q; have B := moving_pos hm b q
  have t1 : 0 ≤ q * sN p / moving M (sN p) q := by positivity
  have t2 : 0 ≤ q * sE p / moving m (sE p) q := by positivity
  unfold slope
  rcases b.eq_or_lt with h | h
  · linarith
  · have : 0 < q * sE p / moving m (sE p) q := by positivity
    linarith

theorem bill_up (p : Split) : StrictMonoOn (fun q => bill M m q p) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun q _ => (bill_slope hM hm p q).continuousAt.continuousWithinAt) fun q hq => ?_
  rw [interior_Ici] at hq
  rw [(bill_slope hM hm p q).deriv]; exact rises hM hm hq p

theorem bill_least {q : ℝ} (hq : 0 ≤ q) (p : Split) : M + m ≤ bill M m q p := by
  rw [← bill_rest hM hm p]; exact (bill_up hM hm p).monotoneOn (Set.mem_Ici.2 le_rfl) hq hq

/-- Its slope has one bound for all splits. -/
theorem bill_lip (hi : ℝ) : ∃ L, 0 < L ∧ ∀ p, ∀ q ∈ Set.Icc 0 hi, ∀ q' ∈ Set.Icc 0 hi, |bill M m q p - bill M m q' p| ≤ L * |q - q'| := by
  obtain ⟨L, hL⟩ := (isCompact_Icc.prod (isCompact_univ (X := Split))).exists_bound_of_continuousOn (s := Set.Icc 0 hi ×ˢ Set.univ) (slopes_continuous hM hm).1.continuousOn
  refine ⟨max L 1, by positivity, fun p q hq q' hq' => ?_⟩
  have := (convex_Icc 0 hi).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun q => bill M m q p) (fun x _ => (bill_slope hM hm p x).hasDerivWithinAt) (fun x hx => (hL (x, p) ⟨hx, trivial⟩).trans (le_max_left L 1)) hq' hq
  simpa [Real.norm_eq_abs] using this

omit hM in
/-- **Slow products are few.** The bill rises at least as the square of the momenta. -/
theorem bill_square {hi : ℝ} (h0 : 0 < hi) : ∃ κ, 0 < κ ∧ ∀ p, ∀ q ∈ Set.Icc 0 hi, κ * q ^ 2 ≤ bill M m q p - (M + m) := by
  let g : Split → ℝ := fun p => sE p / (moving m (sE p) hi + m) + sV p / hi
  have den : ∀ p, 0 < moving m (sE p) hi + m := fun p => add_pos (moving_pos hm (sE_nonneg p) hi) hm
  have cg : Continuous g := (Continuous.div (by fun_prop) (by fun_prop) fun p => (den p).ne').add (by fun_prop)
  have gp : ∀ p, 0 < g p := fun p => by
    have a := sE_nonneg p; have b := sV_nonneg p; have c := some_move p; have d := den p
    have t1 : 0 ≤ sE p / (moving m (sE p) hi + m) := by positivity
    rcases b.eq_or_lt with h | h
    · have : 0 < sE p := by linarith
      have t2 : 0 < sE p / (moving m (sE p) hi + m) := by positivity
      have t3 : 0 ≤ sV p / hi := by positivity
      exact add_pos_of_pos_of_nonneg t2 t3
    · have : 0 < sV p / hi := by positivity
      exact add_pos_of_nonneg_of_pos t1 this
  have ne : (Set.univ : Set Split).Nonempty := ⟨⟨(fun _ => 1, 0), by simp [Prod.norm_def]⟩, trivial⟩
  obtain ⟨p₀, -, hp₀⟩ := isCompact_univ.exists_isMinOn ne cg.continuousOn
  refine ⟨g p₀, gp p₀, fun p q hq => ?_⟩
  have low : g p₀ ≤ g p := hp₀ (Set.mem_univ p)
  have a := sE_nonneg p; have b := sV_nonneg p; have d := den p
  have eN : M ≤ moving M (sN p) q := Real.le_sqrt_of_sq_le (by have := sN_nonneg p; nlinarith [sq_nonneg q, mul_nonneg (sq_nonneg q) this])
  have eE : sE p / (moving m (sE p) hi + m) * q ^ 2 ≤ moving m (sE p) q - m := by
    have r := moving_pos hm a q
    have k : moving m (sE p) q - m = q ^ 2 * sE p / (moving m (sE p) q + m) := by
      rw [eq_div_iff (by positivity)]; linear_combination moving_sq hm a q
    have mono : moving m (sE p) q ≤ moving m (sE p) hi := Real.sqrt_le_sqrt (by have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq.1 hq.2 2) a; linarith)
    rw [k, div_mul_eq_mul_div, mul_comm (sE p)]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have eV : sV p / hi * q ^ 2 ≤ q * sV p := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h0]
    nlinarith [mul_nonneg (mul_nonneg hq.1 b) (sub_nonneg.2 hq.2)]
  calc g p₀ * q ^ 2 ≤ g p * q ^ 2 := mul_le_mul_of_nonneg_right low (sq_nonneg q)
    _ ≤ _ := by simp only [g, add_mul, bill]; linarith
end bill

/-! ## The update -/

/-- The root of the weight of three momenta that sum to zero. -/
def weight (q : ℝ) : ℝ := Real.sqrt (q ^ 5)

@[fun_prop] theorem weight_continuous : Continuous weight := by unfold weight; fun_prop

/-- A function on the band `[0, hi]` and all splits. -/
def onBand (hi : ℝ) (F : ℝ → Split → ℝ) (cF : Continuous fun z : ℝ × Split => F z.1 z.2) : C(Band 0 hi × Split, ℝ) :=
  ⟨fun z => F z.1 z.2, cF.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩

section update
variable (M m hi f : ℝ)

/-- The bill and the coupling on the band `[0, hi]`. -/
def billOn : C(Band 0 hi × Split, ℝ) := onBand hi (bill M m) (bill_continuous M m)
def wayOut : C(Band 0 hi × Split, ℂ) := ⟨fun z => ((f * weight z.1 : ℝ) : ℂ), by fun_prop⟩

variable (ν : Measure Split) [IsFiniteMeasure ν]

/-- **The update of a nucleon of the mass `ε`** with a way out to a nucleon of the mass `M`, a charge of the mass `m` and a neutrino. `f` is the strength. -/
def update (ε : ℝ) : World (All 0 hi ν) →L[ℂ] World (All 0 hi ν) := total (All 0 hi ν) ε (billOn M m hi) (wayOut hi f)
end update

section facts
variable {M m hi : ℝ} (hM : 0 < M) (hm : 0 < m) (h0 : 0 < hi) (ν : Measure Split) [IsFiniteMeasure ν]
include hM hm

/-- **Closed: held**, for each strength. -/
theorem held_if_closed {ε : ℝ} (closed : ε < M + m) (f : ℝ) : ∃ z ≤ ε, ∃ x : World (All 0 hi ν), x.fst = 1 ∧ update M m hi f ν ε x = (z : ℂ) • x :=
  closed_held _ (fun y => bill_least hM hm y.1.2.1 y.2) closed

include h0

/-- **Open: not held**, if the coupling is weak enough and not zero, at each rate below the top of the band. -/
theorem not_held_if_open [ν.IsOpenPosMeasure] {ε : ℝ} (opened : M + m < ε) : ∃ F, 0 < F ∧ ∀ f : ℝ, f ≠ 0 → |f| < F → ∀ z : ℝ, (∃ p, z < bill M m hi p) → ∀ x : World (All 0 hi ν), update M m hi f ν ε x = (z : ℂ) • x → x = 0 := by
  obtain ⟨κ, κ0, hκ⟩ := bill_square (M := M) hm h0
  set C := hi ^ 3 / κ * (All 0 hi ν).real Set.univ with hC
  have C0 : 0 ≤ C := by positivity
  have gap : 0 < ε - (M + m) := sub_pos.2 opened
  refine ⟨Real.sqrt ((ε - (M + m)) / (C + 1)), Real.sqrt_pos.2 (by positivity), fun f f0 fF z ⟨p, hp⟩ x turns => ?_⟩
  have fsq : f ^ 2 * C < ε - (M + m) := by
    have : f ^ 2 < (ε - (M + m)) / (C + 1) := by rw [← sq_abs]; exact (Real.lt_sqrt (abs_nonneg f)).1 fF
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith [sq_nonneg f]
  rcases le_or_gt z (M + m) with low | high
  · -- below the products
    have ae0 : ∀ᵐ y ∂(All 0 hi ν), M + m < billOn M m hi y := by
      have up : ∀ p, StrictMono fun q : Band 0 hi => billOn M m hi (q, p) := fun p q q' h => bill_up hM hm p q.2.1 q'.2.1 h
      filter_upwards [few ν up (M + m)] with y hy
      exact lt_of_le_of_ne (bill_least hM hm y.1.2.1 y.2) hy.symm
    have bd : ∀ᵐ y ∂(All 0 hi ν), ‖wayOut hi f y‖ ^ 2 / (billOn M m hi y - (M + m)) ≤ f ^ 2 * (hi ^ 3 / κ) := by
      filter_upwards [ae0] with y hy
      have q0 : 0 ≤ (y.1 : ℝ) := y.1.2.1
      have k := hκ y.2 y.1 y.1.2
      have n : ‖wayOut hi f y‖ ^ 2 = f ^ 2 * (y.1 : ℝ) ^ 5 := by
        simp only [wayOut, ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        rw [mul_pow, weight, Real.sq_sqrt (by positivity)]
      rw [n, div_le_iff₀ (sub_pos.2 hy)]
      have cube : (y.1 : ℝ) ^ 3 ≤ hi ^ 3 := pow_le_pow_left₀ q0 y.1.2.2 3
      calc f ^ 2 * (y.1 : ℝ) ^ 5 = f ^ 2 * ((y.1 : ℝ) ^ 3 / κ) * (κ * (y.1 : ℝ) ^ 2) := by field_simp
        _ ≤ f ^ 2 * (hi ^ 3 / κ) * (κ * (y.1 : ℝ) ^ 2) := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_left k (by positivity)
    have nn : ∀ᵐ y ∂(All 0 hi ν), 0 ≤ ‖wayOut hi f y‖ ^ 2 / (billOn M m hi y - (M + m)) := by filter_upwards [ae0] with y hy; exact div_nonneg (sq_nonneg _) (sub_pos.2 hy).le
    have meas : AEStronglyMeasurable (fun y => ‖wayOut hi f y‖ ^ 2 / (billOn M m hi y - (M + m))) (All 0 hi ν) :=
      (Measurable.div (by fun_prop) (by fun_prop)).aestronglyMeasurable
    have int : Integrable (fun y => ‖wayOut hi f y‖ ^ 2 / (billOn M m hi y - (M + m))) (All 0 hi ν) := by
      refine Integrable.of_bound meas (f ^ 2 * (hi ^ 3 / κ)) ?_
      filter_upwards [bd, nn] with y h1 h2; rwa [Real.norm_of_nonneg h2]
    refine below_none ae0 int ((integral_mono_ae int (integrable_const _) bd).trans_lt ?_) low turns
    rw [integral_const, smul_eq_mul]
    calc _ = f ^ 2 * C := by rw [hC]; ring
      _ < _ := fsq
  · -- at a rate of the products
    obtain ⟨q, hq, eq⟩ := intermediate_value_Ioo h0.le (f := fun q => bill M m q p) (fun q _ => (bill_slope hM hm p q).continuousAt.continuousWithinAt) (show z ∈ Set.Ioo (bill M m 0 p) (bill M m hi p) by rw [bill_rest hM hm]; exact ⟨high, hp⟩)
    obtain ⟨L, L0, lip⟩ := bill_lip hM hm hi
    refine open_none ν (L := L) (e := billOn M m hi) (h := wayOut hi f) (q₀ := ⟨q, Set.Ioo_subset_Icc_self hq⟩) (p₀ := p) (fun p q q' h => bill_up hM hm p q.2.1 q'.2.1 h) L0 (fun p q q' => lip p q q.2 q' q'.2) hq.1 hq.2 eq ?_ turns
    have : 0 < weight q := Real.sqrt_pos.2 (pow_pos hq.1 5)
    simp only [wayOut, ContinuousMap.coe_mk]
    exact_mod_cast mul_ne_zero f0 this.ne'

/-- **A part goes off for good**, for each strength but zero. It ends as three free products, in some packet of momenta in the band. -/
theorem part_leaves [NeZero ν] (ε : ℝ) {f : ℝ} (f0 : f ≠ 0) : ∃ (cE : Continuous fun z : ℝ × Split => ((bill M m z.1 z.2 : ℝ) : ℂ)) (g : ℝ → Split → ℂ) (cg : Continuous fun z : ℝ × Split => g z.1 z.2) (t₀ : ℝ) (c : ℂ), c ≠ 0 ∧
    Tendsto (fun r => inner ℂ (turn (update M m hi f ν ε) r (light : World (All 0 hi ν))) (out (onAll (fun q p => ((bill M m q p : ℝ) : ℂ)) cE) (onAll g cg) (r + t₀))) atTop (𝓝 c) := by
  have cE : Continuous fun z : ℝ × Split => ((bill M m z.1 z.2 : ℝ) : ℂ) := Complex.continuous_ofReal.comp (bill_continuous M m)
  have cw : Continuous fun z : ℝ × Split => ((f * weight z.1 : ℝ) : ℂ) := by fun_prop
  let b : ContDiffBump (hi / 2) := ⟨hi / 8, hi / 4, by positivity, by linarith⟩
  have bs : ContDiff ℝ (⊤ : ℕ∞) b := b.contDiff
  have b0 : ∀ q, q ∉ Set.Ioo (hi / 4) (3 * hi / 4) → b q = 0 := fun q hq => b.zero_of_le_dist (by
    change hi / 4 ≤ dist q (hi / 2)
    by_contra h
    rw [not_le, Real.dist_eq, abs_lt] at h
    exact hq ⟨by linarith [h.1], by linarith [h.2]⟩)
  let g : ℝ → Split → ℂ := fun q _ => ((b q * weight q : ℝ) : ℂ)
  have cb := bs.continuous
  have cg : Continuous fun z : ℝ × Split => g z.1 z.2 := by fun_prop
  let G : ℝ → ℂ := fun q => ((f * (b q * q ^ 5) : ℝ) : ℂ)
  have Gs : ContDiff ℝ (⊤ : ℕ∞) G := Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (bs.mul (contDiff_id.pow 5)))
  have G_is : ∀ (q : ℝ) (p : Split), star ((f * weight q : ℝ) : ℂ) * g q p = G q := fun q _ => by
    simp only [g, G, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul]; congr 1
    rcases le_or_gt q 0 with h | h
    · rw [b0 q fun k => by linarith [k.1]]; ring
    · have : weight q * weight q = q ^ 5 := Real.mul_self_sqrt (by positivity)
      linear_combination f * b q * this
  have G1 : ContDiff ℝ (⊤ : ℕ∞) (deriv G) := ((contDiff_infty_iff_deriv (𝕜 := ℝ)).1 Gs).2
  have G2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv G)) := ((contDiff_infty_iff_deriv (𝕜 := ℝ)).1 G1).2
  obtain ⟨c0, c1, c2⟩ := slopes_continuous hM hm
  have s : Smooth (fun q p => bill M m q p) (fun q p => slope M m q p) (fun q p => slope' M m q p) (fun q p => slope'' M m q p) (fun q p => star ((f * weight q : ℝ) : ℂ) * g q p) (fun q _ => deriv G q) (fun q _ => deriv (deriv G) q) :=
    { rise := fun p q => bill_slope hM hm p q
      dv := fun p q => slope_slope hM hm p q
      ddv := fun p q => slope_slope' hM hm p q
      dG := fun p q => by simp only [G_is]; exact (Gs.differentiable (by simp) q).hasDerivAt
      ddG := fun p q => (G1.differentiable (by simp) q).hasDerivAt
      c0 := c0
      c1 := c1
      c2 := c2
      C0 := by simp only [G_is]; exact Gs.continuous.comp continuous_fst
      C1 := G1.continuous.comp continuous_fst
      C2 := G2.continuous.comp continuous_fst }
  have pos : 0 < ∫ q in (hi / 4)..(3 * hi / 4), b q * q ^ 5 := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ((cb.mul (by fun_prop)).intervalIntegrable _ _) (fun q hq => ?_) (by linarith)
    have : 0 < b q := b.pos_of_mem_ball (by
      change dist q (hi / 2) < hi / 4
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hq.1, hq.2])
    have q0 : 0 < q := by linarith [hq.1]
    positivity
  obtain ⟨t₀, c, hc, lim⟩ := leaves_in_space (lo := 0) (hi := hi) ν s cE cg cw (a := hi / 4) (b := 3 * hi / 4) (by positivity) (by linarith) (by linarith) (fun q hq p => rises hM hm (by linarith [hq.1]) p)
    (fun q hq p => by simp only [g, b0 q hq]; simp) (by
      simp only [G_is, integral_const]
      have e : ∫ q in (hi / 4)..(3 * hi / 4), G q = ((f * ∫ q in (hi / 4)..(3 * hi / 4), b q * q ^ 5 : ℝ) : ℂ) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal]
      rw [e]
      have n : (ν.real Set.univ) ≠ 0 := by simp [Measure.real, ENNReal.toReal_eq_zero_iff, NeZero.ne ν, measure_ne_top]
      exact smul_ne_zero n (by exact_mod_cast mul_ne_zero f0 pos.ne')) ε
  exact ⟨cE, g, cg, t₀, c, hc, lim⟩
end facts

/-! ## The two nucleons -/

/-- **The channel of the neutron is open**, with the electron as the unit of mass. It has more than 1.53 to spare. -/
theorem neutron_open : CompositeMasses.proton + 1 + 1.53 < CompositeMasses.neutron := by
  have := CompositeMasses.proton_value; have := CompositeMasses.neutron_value; linarith

/-- **That of the proton is closed.** -/
theorem proton_closed : CompositeMasses.proton < CompositeMasses.neutron + 1 := by linarith [neutron_open]

theorem proton_pos : 0 < CompositeMasses.proton := by linarith [CompositeMasses.proton_value]
theorem neutron_pos : 0 < CompositeMasses.neutron := by linarith [CompositeMasses.neutron_value]

section nucleons
variable (hi : ℝ) (ν : Measure Split) [IsFiniteMeasure ν]

/-- **The proton is held**, with its way to `n e⁺ ν` in the update, for each strength. -/
theorem proton_held (f : ℝ) : ∃ z ≤ CompositeMasses.proton, ∃ x : World (All 0 hi ν), x.fst = 1 ∧ update CompositeMasses.neutron 1 hi f ν CompositeMasses.proton x = (z : ℂ) • x ∧
    ∀ t, ‖inner ℂ x (turn (update CompositeMasses.neutron 1 hi f ν CompositeMasses.proton) t (light : World (All 0 hi ν)))‖ = 1 := by
  obtain ⟨z, hz, x, x1, turns⟩ := held_if_closed (hi := hi) neutron_pos one_pos ν proton_closed f
  exact ⟨z, hz, x, x1, turns, fun t => (never_fades turns x1 t).2⟩

/-- **The neutron is not held**, with its way to `p e ν̄` in the update: no state has one rate for the whole, below the top of the band. -/
theorem neutron_not_held (h0 : 0 < hi) [ν.IsOpenPosMeasure] : ∃ F, 0 < F ∧ ∀ f : ℝ, f ≠ 0 → |f| < F → ∀ z : ℝ, (∃ p, z < bill CompositeMasses.proton 1 hi p) →
    ∀ x : World (All 0 hi ν), update CompositeMasses.proton 1 hi f ν CompositeMasses.neutron x = (z : ℂ) • x → x = 0 :=
  not_held_if_open proton_pos one_pos h0 ν (by linarith [neutron_open])

/-- **In a whole where the proton costs `B` more, the neutron is held**, if `B` is not less than what the neutron has to spare. -/
theorem kept_in_a_whole {B : ℝ} (hB : CompositeMasses.neutron - CompositeMasses.proton - 1 < B) (f : ℝ) : ∃ z ≤ CompositeMasses.neutron, ∃ x : World (All 0 hi ν), x.fst = 1 ∧ update (CompositeMasses.proton + B) 1 hi f ν CompositeMasses.neutron x = (z : ℂ) • x :=
  held_if_closed (by linarith [proton_pos, neutron_open]) one_pos ν (by linarith) f

/-- **A part of the neutron goes off as `p e ν̄` for good.** -/
theorem neutron_leaves (h0 : 0 < hi) [NeZero ν] {f : ℝ} (f0 : f ≠ 0) : ∃ (cE : Continuous fun z : ℝ × Split => ((bill CompositeMasses.proton 1 z.1 z.2 : ℝ) : ℂ)) (g : ℝ → Split → ℂ) (cg : Continuous fun z : ℝ × Split => g z.1 z.2) (t₀ : ℝ) (c : ℂ), c ≠ 0 ∧
    Tendsto (fun r => inner ℂ (turn (update CompositeMasses.proton 1 hi f ν CompositeMasses.neutron) r (light : World (All 0 hi ν))) (out (onAll (fun q p => ((bill CompositeMasses.proton 1 q p : ℝ) : ℂ)) cE) (onAll g cg) (r + t₀))) atTop (𝓝 c) := part_leaves proton_pos one_pos h0 ν CompositeMasses.neutron f0
end nucleons

end HadronTransitions.OpenChannel
