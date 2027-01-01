import E8Transitions.OpenRoom
import Mathlib.Tactic

/-!
# The field that goes with a moving charge

A charge that moves at a steady speed `v` drives each wave of light of the links with the rate `ν = k·v`. Here a wave of light is an oscillator with the rate `ω`, and the charge is a given source `J`. Both are premises. They are fair for weak fields (`tools/whole_numbers.py`).

* `steady`, `forced`: **if `ω` is not `k·v`, there is exactly one amplitude that goes along with the charge**, `−J/(ω − k·v)`. Beside it there can be free light.
* `resonant`, `secular`: at `ω = k·v` there is none. The wave then grows with the time.
* `after`: **when the speed changes, what goes off is the old field less the new one.** It is a free wave of constant weight. So the light of a charge is no sum over its hops. From rest and for long waves this gives the count of `Write.soft_count`. The current (`Current.velocity`) and the shift of the rate are then no premises there.

**Short waves.** On the lattice short light is slower than long light. `short_pole`, `interior`: so a source that is slower than long light can still meet a short wave at `ω = k·v`. `soft_safe`: long waves are safe.

**A free charge is another case: it has to pay.** `needs`: the light can not cost more than the rate of the charge above rest. A slow charge has little, so short light is shut to it. By number (`tools/recoil.py`), with the recoil and in eight directions, the first wave of light opens where the charge gets as fast as long light. **So the short waves do no harm to a slow charge that starts from rest in its band.** A wave high in the band can have the group speed zero and still give off light. So the speed alone does not decide it.

**Not shown here:** that a charge and its field are held together in the whole pulse.
-/
noncomputable section
namespace E8Transitions.Following
open OpenRoom Filter Topology
open Real (cos sin)
open scoped Real

/-- The rate of light along an axis. -/
theorem axis (k : ℝ) : lightRate k ^ 2 = 64 * (4 * (1 - cos (k/2))) := by
  unfold lightRate
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num),show k/2 = 2*(k/4) by ring,
    Real.cos_two_mul, Real.sin_sq]
  ring

/-- **A source slower than long light can meet a short wave.** The speed is `(16/π, 1)`, in units of the price of a hop. -/
theorem short_pole : (16/π)^2 + 1^2 < (4*√2)^2 ∧
    lightRate π = π * (16/π) ∧ Real.pi < lightRate π := by
  have t : lightRate π = 16 := by
    rw [lightRate, Real.sin_pi_div_four]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have h := Real.pi_gt_three
  rw [t]
  refine ⟨?_, by field_simp, by linarith [Real.pi_lt_four]⟩
  rw [mul_pow, Real.sq_sqrt (by norm_num), div_pow]
  field_simp
  nlinarith

open Complex in
/-- An amplitude that goes along with the source solves the driven equation exactly if it is this one. -/
theorem steady (ω ν : ℝ) (J a : ℂ) :
    (∀ t : ℝ, HasDerivAt (fun s : ℝ => a * exp (-I * ν * s))
      (-I * (ω * (a * exp (-I * ν * t)) + J * exp (-I * ν * t))) t) ↔
      ((ω:ℂ) - ν) * a = -J := by
  have d (t : ℝ) : HasDerivAt (fun s : ℝ => a * exp (-I * ν * s))
      (a * (exp (-I * ν * t) * (-I * ν))) t := by
    simpa using (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-I * (ν:ℂ))).cexp.const_mul a)
  constructor
  · intro h
    have e := (d 0).unique (h 0)
    simp only [ofReal_zero, mul_zero, exp_zero, mul_one, one_mul] at e
    apply mul_left_cancel₀ I_ne_zero
    linear_combination e
  · intro h t
    convert d t using 1
    linear_combination -I * exp (-I * ν * t) * h

/-- **Off resonance there is exactly one.** -/
theorem forced {ω ν : ℝ} (ne : ω ≠ ν) (J a : ℂ) :
    ((ω:ℂ) - ν) * a = -J ↔ a = -J / ((ω:ℂ) - ν) := by
  rw [eq_div_iff (sub_ne_zero.mpr (by exact_mod_cast ne)), mul_comm]

/-- **At resonance there is none.** -/
theorem resonant (ω : ℝ) {J : ℂ} (hj : J ≠ 0) :
    ¬ ∃ a : ℂ, ((ω:ℂ) - ω) * a = -J := by simp [hj]

open Complex in
/-- At resonance the light grows with the square of the time. -/
theorem secular (ω t : ℝ) (J : ℂ) :
    HasDerivAt (fun s : ℝ => -I * J * s * exp (-I * ω * s))
      (-I * (ω * (-I * J * t * exp (-I * ω * t)) + J * exp (-I * ω * t))) t ∧
    ‖-I * J * t * exp (-I * ω * t)‖^2 = ‖J‖^2 * t^2 := by
  constructor
  · have d := Complex.ofRealCLM.hasDerivAt (x := t)
    convert (d.const_mul (-I * J)).mul (d.const_mul (-I * (ω:ℂ))).cexp using 1
    · rfl
    · simp; ring
  · rw [show -I * (ω:ℂ) * t = ((-(ω*t):ℝ):ℂ) * I by push_cast; ring]
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]
    simp [mul_pow]

open Complex in
/-- **After a sudden change the old field less the new one goes off as a free wave.** -/
theorem after (ω ν t : ℝ) (J a old : ℂ) (h : ((ω:ℂ)-ν)*a = -J) :
    let z := fun s : ℝ => a * exp (-I * ν * s) + (old-a) * exp (-I * ω * s)
    z 0 = old ∧ HasDerivAt z (-I * (ω * z t + J * exp (-I * ν * t))) t ∧
    ‖z t - a * exp (-I * ν * t)‖ = ‖old-a‖ := by
  intro z
  refine ⟨by simp [z], ?_, ?_⟩
  · have f := (steady ω ν J a).2 h t
    have g := (steady ω ω 0 (old-a)).2 (by simp) t
    convert f.add g using 1
    dsimp [z]
    ring
  · dsimp only [z]
    rw [add_sub_cancel_left, norm_mul, show -I * (ω:ℂ) * t = ((-(ω*t):ℝ):ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I, mul_one]
/-- **Long waves are safe** for each source that is slower than long light. -/
theorem soft_safe {v : ℝ} (h : v < 4 * √2) :
    ∀ᶠ k in 𝓝[>] (0:ℝ), v*k < lightRate k := by
  have d := (light_deriv 0).tendsto_slope_zero_right
  simp only [zero_div, Real.cos_zero, mul_one] at d
  filter_upwards [d.eventually (lt_mem_nhds h), self_mem_nhdsWithin] with k hk kp
  have h0 : 0 < k := kp
  have hh : v < (lightRate k) / k := by
    simpa [lightRate, div_eq_inv_mul, smul_eq_mul] using hk
  exact (lt_div_iff₀ h0).mp hh

section
open Real

/-- The same strictly inside the zone. -/
theorem interior : ∃ k v : ℝ, 0 < k ∧ k < π ∧ v^2 + 1^2 < (4*√2)^2 ∧
    lightRate k = k * v ∧ π < lightRate k := by
  have hc : ContinuousAt lightRate π := (light_deriv _).continuousAt
  have h := hc.div (continuousAt_id (x := π)) pi_ne_zero
  have ht : lightRate π = 16 := by rw [short_pole.2.1]; field_simp
  have b : ∀ᶠ k in 𝓝 π, (lightRate k / k)^2 + 1^2 < (4*√2)^2 := by
    have p : (lightRate π / π)^2 + 1^2 < (4*√2)^2 := by rw [ht]; exact short_pole.1
    have j : ContinuousAt (fun k => (lightRate k / k)^2 + 1^2) π := (h.pow 2).add continuousAt_const
    exact j.eventually (gt_mem_nhds p)
  have t : ∀ᶠ k in 𝓝[<] π, 0 < k ∧ k < π ∧
      (lightRate k / k)^2 + 1^2 < (4*√2)^2 ∧ π < lightRate k := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds pi_pos),
      self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds b,
      eventually_nhdsWithin_of_eventually_nhds (hc.eventually (lt_mem_nhds short_pole.2.2))]
      with k a d e f using ⟨a,d,e,f⟩
  obtain ⟨k,hk,p,u,l⟩ := t.exists
  exact ⟨k,_,hk,p,u,by field_simp,l⟩

end

/-! ## With the recoil -/

/-- **A charge can only give off light that costs no more than its own rate above rest.** This holds in all directions, for each wave of light. -/
theorem needs {c m w : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (p r : Fin 3 → ℝ)
    (paid : RootHop.rate (RootHop.motion c r) (RootHop.lift c m r) + w ≤ RootHop.rate (RootHop.motion c p) (RootHop.lift c m p)) :
    w ≤ RootHop.rate (RootHop.motion c p) (RootHop.lift c m p) - c * m := by
  linarith [RootHop.least hc hm r]

end E8Transitions.Following
