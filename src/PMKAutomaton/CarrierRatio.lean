import PMKAutomaton.LightSpectrum
import PMAction.PairedRootFlip

/-!
# Economy reduces the forward hierarchy to a carrier magnitude ratio

For one type with nonzero equal small-carrier norm k, Economy gives
(‖delta‖/k)^3 = ‖K‖/k. This is K/k only when K is nonnegative real.
No carrier magnitude is selected. The forward mass ratio is invariant under
reciprocal t; the individual masses scale together by t^(-4), so an overall
scale and a ratio alone do not tag the class-resolved carrier branch. An
independent wall/class-resolved carrier norm would distinguish it except at one.
The reversed orientation does not have this same reciprocal symmetry.

The reference/class/count inventory in OVERVIEW reports which objects are
conditional networks, coordinate diagnostics, or free amplitudes. In particular,
equal-leg floating and clamped admittances differ; neither is a Hamiltonian
carrier rate without its event-duration and update map. A four-simple-reflection
word and a two-root-reflection word implement the same internal coordinate swap.
Their lengths are certificates in different generating sets, not minimum prices.
-/
noncomputable section
namespace PMKAutomaton.CarrierRatio
open Matrix PMAction PMAction.CarrierEvents LightSpectrum

/-- Economy fixes the magnitude ratio; it does not fix the phase of K. -/
theorem economy_ratio (d K s c : ℂ) (k : ℝ) (hk : 0<k)
 (hs : ‖s‖=k) (hc : ‖c‖=k) (hd : d^3= -(K*c*s)) :
 (‖d‖/k)^3=‖K‖/k := by
 have hdn : ‖d‖=(‖d‖/k)*k := by field_simp
 have hK := heavy_norm d K s c k (‖d‖/k) hk hs hc hdn hd
 apply (eq_div_iff hk.ne').mpr
 exact hK.symm

/-- In the nonnegative-real heavy-amplitude convention this is t^3=K/k.
For complex amplitudes the preceding norm statement is the exact result. -/
theorem economy_real_ratio (d s c : ℂ) (K k : ℝ) (hK : 0≤K) (hk : 0<k)
 (hs : ‖s‖=k) (hc : ‖c‖=k) (hd : d^3= -((K:ℂ)*c*s)) :
 (‖d‖/k)^3=K/k := by
 have hn : ‖(K:ℂ)‖=K := by simp [Complex.norm_real,abs_of_nonneg hK]
 simpa only [hn] using economy_ratio d (K:ℂ) s c k hk hs hc hd

private theorem smallRoot_scale (b p a : ℝ) (hp : 0≤p) (ha : 0<a) :
 smallRoot (b/a) (p/a^2)=smallRoot b p/a := by
 have he : (b/a)^2+4*(p/a^2)=(b^2+4*p)/a^2 := by field_simp <;> ring
 unfold smallRoot
 rw [he,Real.sqrt_div (by positivity : 0≤b^2+4*p),Real.sqrt_sq ha.le]
 field_simp <;> ring

theorem reciprocal_masses (k t : ℝ) (ht : 0<t) :
 plusSmall k (1/t)=plusSmall k t/t^4 ∧ plusLarge k (1/t)=plusLarge k t/t^4 := by
 have ht4 : 0<t^4 := by positivity
 have hb : |(1/t)^4-1|=|t^4-1|/t^4 := by
  have he : (1/t)^4-1= -(t^4-1)/t^4 := by field_simp <;> ring
  rw [he,abs_div,abs_neg,abs_of_pos ht4]
 have hp : plusProduct (1/t)=plusProduct t/(t^4)^2 := by
  unfold plusProduct; field_simp <;> ring
 have hroot : smallRoot |(1/t)^4-1| (plusProduct (1/t))=
   smallRoot |t^4-1| (plusProduct t)/t^4 := by
  rw [hb,hp]
  exact smallRoot_scale _ _ _ (by unfold plusProduct; positivity) ht4
 constructor
 · unfold plusSmall
   rw [hroot]
   ring
 · unfold plusLarge
   rw [hroot,hb]
   ring

/-- The forward spectrum ratio cannot determine the carrier ratio's branch. -/
theorem reciprocal_spectrum_ratio (k t : ℝ) (ht : 0<t) :
 plusLarge k (1/t)/plusSmall k (1/t)=plusLarge k t/plusSmall k t := by
 obtain ⟨hs,hl⟩ := reciprocal_masses k t ht
 rw [hs,hl]
 exact div_div_div_cancel_right₀ (ne_of_gt (pow_pos ht 4)) _ _

/-- A wall/class-resolved carrier-amplitude readout distinguishes the two
branches except at ratio one. The unordered mass spectrum supplies no such tag. -/
theorem resolved_ratio_distinguishes (r : ℝ) (hr : 0<r) : r=1/r ↔ r=1 := by
 rw [eq_div_iff hr.ne']
 constructor
 · intro h; nlinarith
 · intro h; rw [h]; norm_num

/-- Continuously free carrier data satisfy Economy. This family is a witness,
not a selected rate law or a fit. -/
theorem free_carrier_family (t : ℝ) (ht : 0<t) :
 (-(t:ℂ))^3= -(((t:ℂ)^3)*1*1) ∧
 ‖(1:ℂ)‖=1 ∧ ‖(-(t:ℂ))‖=t ∧ ‖((t:ℂ)^3)‖=t^3 := by
 simp [norm_pow,Complex.norm_real,abs_of_pos ht]
 <;> ring

/-- Two existing generating sets certify the same internal coordinate swap.
Neither number is asserted to be a minimum or a physical price. -/
theorem coordinate_swap_words :
 (CarrierWeyl.word 0).length=4 ∧
 ∀ (c : Fin 3) (v : Carrier c),CarrierWeyl.lookup c 0 v=
   PairedRootFlip.rootEvent c 1 0 (PairedRootFlip.rootEvent c 1 2 v) := by
 constructor
 · rfl
 · decide +kernel

/-- Reciprocal ambiguity is a forward-orientation result. The reversed
operator has different scale-free Gram invariants at t=2 and t=1/2. -/
theorem reverse_reciprocal_invariants_differ :
 reverseTrace (2:ℚ) ^ 2 * reverseProductSq (1/2) ≠
 reverseTrace (1/2:ℚ)^2 * reverseProductSq 2 := by
 norm_num [reverseTrace,reverseProductSq]

/-- Conditional equal-leg network accounts; these are not carrier rates
without a common event-duration and update law. -/
theorem equal_leg_ratios (a : ℝ) (ha : 0<a) :
 (1:ℝ)/(a/2)=2/a ∧ (1:ℝ)/(a/3)=3/a := by
 constructor <;> field_simp <;> ring

end PMKAutomaton.CarrierRatio
