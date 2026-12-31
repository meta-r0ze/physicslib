import E8Transitions.OneNumber
import E8Transitions.SilentPair
import E8Action.ColourPrice
import E8Action.D4Dispersion
import PersistenceMechanics.TickRegistration

/-!
# How many links does light go over in a tick?

The number is `ρ` (`ParticleSubstrate.HopsPerUpdate`). **The clock, the held record, the speeds and `α` do not fix it.** What they leave is a family with one free number.

* `held`: for each price `t` of a hop there is a wave of matter at rest that is held and turns by `1/43` in a tick. Its mass on the links is `1/(43 t)`. **So `ρ` is the mass of the electron in units of the links**, and no number of the clock.
* `clock`: a silent total times any number keeps the clock, the size and its bill.
* `family`: for each `ρ` there are prices with one speed for light and matter and with the same `α`.

**When is a triangle read again?** `E8Action.LoopReading.one_event` says that the six views of a triangle are one event. It does not say how often it comes.
* `windows`: a comparison that is done again before its flag is cleared counts once. After each clearing it counts again. So the question is what clears the flag.
* `transfer`: with `n` readings in a tick, each at the price `L` for a link with the colour of a quark, `(ρ/n)² = 3 L/16`.
* `own_clock`: **if the links clear the flag by their own coming and going, `n` goes with `ρ`, and `ρ` drops out.** What is left is a test: `3 L k² = 16`, with `k` readings for each step of light. The two estimates `4.74` and `6.3` for `L` (`E8Action.TickTransfer`) give `k` between `0.92` and `1.07`. So one reading for each step of light fits. If a triangle is read once in a tick and not more, the same numbers give a `ρ` near one.

`corner`: the walk of `E8Action.D4Dispersion` and light on the silent links are not one thing at short waves. They can agree at long waves.

**Premises.** A bill of comparisons is the bill of the flux, with the half of `E8Action.ColourPrice`. The prices `L` are for one cell alone.
-/

noncomputable section
namespace E8Transitions.Pace
open Real Matrix ClockStep PersistenceMechanics.TickRegistration

/-! ## A family with one free number -/

/-- For `ρ` steps of light and `n` readings of a triangle in a tick: the price of a hop, the gap of the record, the prices of the links, and `α`. -/
theorem family (r n a : ℝ) (hr : 0 < r) (hn : 0 < n) (ha : 0 < a) :
    let t := r / (4 * √2)
    let B := n / 2
    let e := 8*r^2/n
    let q := 8*π*r*a
    let b := 2*r^2/q
    0 < t ∧ 4*√2*t = r ∧ (1/43 : ℝ)/r = 1/(43*r) ∧ e*B = 128*t^2 ∧ e/2*(4/3) = 16*r^2/(3*n) ∧ q*b = 64*t^2 ∧ OneNumber.alpha q t = a := by
  have h : (√2)^2 = 2 := sq_sqrt (by norm_num)
  have v : 4*√2*(r / (4*√2)) = r := by field_simp
  have u : (r / (4*√2))^2 = r^2/32 := by rw [div_pow,mul_pow,h]; norm_num
  refine ⟨by positivity, v, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_div]
  · rw [u]; field_simp; ring
  · ring
  · rw [u]; field_simp; ring
  · unfold OneNumber.alpha
    rw [v]; field_simp

/-- A silent total times a number: the size, the clock and the bill are kept. -/
theorem clock {ι : Type} [Fintype ι] [DecidableEq ι] {T H C : Matrix ι ι ℂ} {w : ℂ} (unit : Tᴴ*T = 1) (herm : Hᴴ = H)
    (ticks : C*T = w • (T*C)) (silent : C*H = H*C) (kept : H*T = T*H) (r : ℝ) :
    let K := (r : ℂ) • H
    (ticked T K)ᴴ * ticked T K = 1 ∧ C*ticked T K = w • (ticked T K*C) ∧ K*ticked T K = ticked T K*K := by
  refine ⟨ticked_unitary unit ?_, ticked_clock ticks ?_, ticked_kept ?_⟩
  · simp [herm]
  · rw [Matrix.mul_smul, Matrix.smul_mul,silent]
  · rw [Matrix.smul_mul, Matrix.mul_smul,kept]

open RootHop SilentPair E8Action PersistenceMechanics.HeldRecord in
/-- **Each price of a hop has a record that turns by `1/43`.** -/
theorem held (t : ℝ) (ht : 0 < t) :
    let m := 1/(43*t)
    ∃ ψ, Held (OnePulse.pulse (total (motion t 0) (lift t m 0))) (Complex.exp (-(Complex.I * ((1/43:ℝ) : ℂ)))) ψ wall := by
  intro m
  have hm : 0 < m := by unfold m; positivity
  have e : rate (motion t 0) (lift t m 0) = 1/43 := by
    rw [(pair_least ht.le hm.le).2]
    unfold m
    field_simp
  have h := matter_held ht hm 0 (by rw [e]; linarith [pi_gt_three]) (η:=1) (Or.inl rfl)
  rw [e,one_mul] at h
  exact h

/-! ## When a triangle is read again -/

/-- One word done many times before it is cleared is one event. Words that are cleared count each. -/
theorem windows {T : Type} [DecidableEq T] (v : List (Step T Bool)) (k : T) (one : registered false v = {(k,true)}) (n : ℕ) :
    (registered false ((List.replicate (n+1) v).flatten)).card = 1 ∧ (∑ _ : Fin (n+1), (registered false v).card) = n+1 := by
  have h : ∀ m : ℕ, registered false ((List.replicate (m+1) v).flatten) = {(k,true)} := by
    intro m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [List.replicate_succ, List.flatten_cons]
      unfold registered at *
      rw [List.toFinset_append, Finset.filter_union,one,ih,Finset.union_idempotent]
  simp [h,one]

/-- One speed and the price of a link give the number of readings. -/
theorem calibration {r n t e s : ℝ} (speed : 4*√2*t = r) (matchPrice : e*(n/2) = 128*t^2) (link : s = e/2*(4/3)) : 3*s*n = 16*r^2 := by
  rw [← speed, mul_pow, mul_pow, sq_sqrt (by norm_num), link]
  linear_combination 4 * matchPrice

/-- **The price of one reading gives the steps of light for a reading.** -/
theorem transfer {r n L : ℝ} (hn : 0 < n) (bill : 3*(n*L)*n = 16*r^2) : (r/n)^2 = 3*L/16 := by
  rw [div_pow]
  field_simp
  nlinarith

/-- **With `k` readings for each step of light, `ρ` drops out.** -/
theorem own_clock {r k L : ℝ} (hr : 0 < r) : 3*((k*r)*L)*(k*r) = 16*r^2 ↔ 3*L*k^2 = 16 := by
  constructor <;> intro h
  · have : r^2 * (3*L*k^2 - 16) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with z | z
    · exact absurd z (by positivity)
    · linarith
  · linear_combination r^2 * h

open SilentPair E8Action in
/-- At the momentum `π` along an axis the two laws for a wave with no mass part. -/
theorem corner (E : ℝ) (pos : 0 ≤ E) (wave : E^2 = 2 * (4 * (1 - cos (π/2)))) : D4Dispersion.poleCosh 1 0 (K π) < cosh E := by
  have p : D4Dispersion.poleCosh 1 0 (K π) = 7 := by norm_num [D4Dispersion.poleCosh, K, Fin.sum_univ_three]
  rw [p]
  rw [cos_pi_div_two] at wave
  have hp : 0 < E := by nlinarith
  have s := pow_lt_pow_left₀ (self_lt_sinh_iff.mpr (show 0 < E/4 by positivity)) (by positivity) (by decide : (2:ℕ) ≠ 0)
  have a := cosh_two_mul (E/4)
  rw [show 2*(E/4)=E/2 by ring, cosh_sq] at a
  have b : 2 < cosh (E/2) := by nlinarith
  have c := cosh_two_mul (E/2)
  rw [show 2*(E/2)=E by ring] at c
  nlinarith [cosh_sq (E/2)]

end E8Transitions.Pace
