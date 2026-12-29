import E8Transitions.OneNumber
import E8Transitions.LightSpeed
import E8Transitions.RestAndInertia
import E8Action.CountedEvents
import E8Action.LinearGravity
import E8Action.Machine.NativeCarrierProtocol

/-!
# A site with a load

A load changes two things at a site: the clock has the factor `N`, and a cell has the length `b`. An empty place has `N = 1` and `b = 1`. This module has what is known of the two. **No operation of the machine is known that changes them**, so a load that does it is a premise.

**1. Nothing waits** (`moves_blind`, `never_waits`, `side_by_side`). Where the content of a slot goes does not depend on what is in any other slot, and two records with no coupling move as if each were alone. So a load is not a queue, and `N` is not the chance that a site is free.

**2. How often a site counts.** A cell has `N b³` own events in a tick (`cell`).
* `clock_fixes`: for one record, the statement that its clock has the factor `N` is the statement that its site counts `N b³` times.
* `light_fixes`: light then has the speed of matter, and with no other count.
* `pull_fixes`: the pull of a load at a fixed number of atoms away is that of an empty place, with this count and no other.
* `native_count`: nothing has to supply more work. A record is smaller in sites and slower in ticks.

**3. The links** (`together_iff`, `as_a_hop`). The price of the number on a link and that of the flux both get the factor of a hop, `N/b`, **because space has three directions.** So `α` stays (`alpha_stays`).
* `links_follow`: the same follows with no count of events, from light with the speed of matter and one `α`. `no_echo`: and from light that is not sent back.
* `far_drifts`, `price_follows`: the pull far away also has a part from the vacuum of matter. With the prices of 3 it drifts with the length of a cell, by the logarithm. This is open.

**4. A record there** (`clock_is`, `light_whole`). A wave of matter has the rate `N/b` times that of an empty place, for the mass `m b` in prices of a hop. No wave of light breaks up.
* `scale_seen`: the shortest wave against the wave at rest tells `b`. `blind_when_fine`: for hops that are fine against the wave nothing of this is left.
* `response_light`: near `N b = 1` the bill of light goes down twice as fast with the depth as that of a record at rest.

**5. What holds `N` and `b`, by the bill** (`both_bill`). This is the one bill of `E8Action.LinearGravity` for small changes of both.
* `product`, `round`: at rest it is a plain product of the slopes of `√b` and `N √b`. So these two add up for many loads, and the exact round solution of General Relativity is of this form. `chart`: read by the area of the shell it is the free share `1 − K/ν` of `E8Action.CapacityMetric`.
* `outcome`: near a load at rest `N b = 1` is an outcome to first order. `bend_by_tie`: light is then bent by the measured amount, and by no other rule `N b^n = 1`.
* `tied`: with `N b = 1` put in by hand depths `−log N` would add up. `parts`: the round solution does not obey this beyond first order.

**6. Two loads at one site** (`order_free`, `shared_defect`). That no order is preferred does not make them independent. Two loads that take from one capacity give one share in each order, and it is not the product of the two shares.

**Premises.** The site is alike in all directions. The bill counts the same for each own volume and own time. In 5 the bill of small changes holds at each scale by this count.

An even change of `N` and `b` in all places is in `PMCosmology.EvenSky`.
-/

noncomputable section
namespace E8Transitions.LoadedSite
open Finset Filter Topology SilentPair OpenRoom LightSpeed

/-! ## 1. Nothing waits -/

section Native
open E8Action.NativeCarrierState E8Action.NativeCarrierProtocol
variable {X A : Type*} [DecidableEq X]

/-- **Each content goes its way**, for each number of ticks, whatever else is there. -/
theorem moves_blind (o : X) (e : Equiv.Perm X) (n : ℕ) (s : Config X A) : (tick o e)^[n] s = s ∘ (lookup o e)^[n] := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih, Function.iterate_succ']; rfl

/-- **So no load holds it up**: two worlds with the same content at one slot have the same content where it goes. -/
theorem never_waits (o : X) (e : Equiv.Perm X) (n : ℕ) (s t : Config X A) (p : X × E8Action.NativeCarrierState.C) (same : s ((lookup o e)^[n] p) = t ((lookup o e)^[n] p)) :
    (tick o e)^[n] s p = (tick o e)^[n] t p := by
  rw [moves_blind, moves_blind]; exact same
end Native

/-- **Two records side by side**: the joint update of two parts with no coupling moves each as if it were alone. -/
theorem side_by_side {ι κ : Type*} [Fintype ι] [Fintype κ] (U : Matrix ι ι ℂ) (V : Matrix κ κ ℂ) (ψ : ι → ℂ) (χ : κ → ℂ) (i : ι) (k : κ) :
    ∑ j, ∑ l, U i j * V k l * (ψ j * χ l) = (∑ j, U i j * ψ j) * ∑ l, V k l * χ l := by
  rw [sum_mul_sum]; exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring

/-! ## 2. How often a site counts -/

/-- **The own events of a cell**, by the definition of `E8Action.CountedEvents`. -/
theorem cell {N b : ℝ} (hN : 0 < N) (hb : 0 < b) (x : E8Action.CapacityMetric.Point) : E8Action.CountedEvents.events ![fun _ => -(N ^ 2), fun _ => b ^ 2, fun _ => b ^ 2, fun _ => b ^ 2] x = N * b ^ 3 := by
  unfold E8Action.CountedEvents.events
  have : ∏ a, (![fun _ => -(N ^ 2), fun _ => b ^ 2, fun _ => b ^ 2, fun _ => b ^ 2] : Fin 4 → E8Action.CapacityMetric.Point → ℝ) a x = -(N * b ^ 3) ^ 2 := by
    simp [Fin.prod_univ_four]; ring
  rw [this, abs_neg, abs_of_nonneg (by positivity), Real.sqrt_sq (by positivity)]

/-- **The clock of one record fixes how often its site counts.** One record in its own volume has the density `1/b³` for each cell. -/
theorem clock_fixes {m N b μ : ℝ} (hm : m ≠ 0) (hb : 0 < b) : m * (μ / b ^ 3) = N * m ↔ μ = N * b ^ 3 := by
  rw [mul_comm N, mul_right_inj' hm, div_eq_iff (by positivity)]

/-- **So does the common speed of light and matter.** Both prices of a link are `μ/b⁴` in three directions. -/
theorem light_fixes {N b μ : ℝ} (hb : 0 < b) : μ / b ^ 4 = N / b ↔ μ = N * b ^ 3 := by
  rw [div_eq_div_iff (by positivity) hb.ne']
  constructor
  · intro h
    have : b * (μ - N * b ^ 3) = 0 := by linear_combination h
    linarith [(mul_eq_zero.1 this).resolve_left hb.ne']
  · rintro rfl; ring

/-- The depth at `n` atoms from a load `N m`. A difference between neighbours costs `μ/b²`, and `n` atoms are `n/(m b)` hops, up to a factor. -/
def depthAt (g m n N b μ : ℝ) : ℝ := g * (N * m) / (μ / b ^ 2) / (n / (m * b))

/-- **And so does a pull that stays.** -/
theorem pull_fixes {g m n N b μ : ℝ} (hg : g ≠ 0) (hm : m ≠ 0) (hn : n ≠ 0) (hN : 0 < N) (hb : 0 < b) (hμ : 0 < μ) : depthAt g m n N b μ = depthAt g m n 1 1 1 ↔ μ = N * b ^ 3 := by
  have e : depthAt g m n N b μ = g * m ^ 2 / n * (N * b ^ 3 / μ) := by unfold depthAt; field_simp
  have e' : depthAt g m n 1 1 1 = g * m ^ 2 / n * 1 := by unfold depthAt; field_simp
  have q : g * m ^ 2 / n ≠ 0 := by positivity
  rw [e, e', mul_right_inj' q, div_eq_one_iff_eq hμ.ne']
  exact eq_comm

/-- **No work is added.** One own volume for one own update takes `1/(N b³)` of the site ticks of an empty place, and this times the count is one. -/
theorem native_count {N b : ℝ} (hN : 0 < N) (hb : 0 < b) : 1 / N * (1 / b ^ 3) * (N * b ^ 3) = 1 := by field_simp

/-! ## 3. The links -/

/-- The factor of a term with the power `k` of the length of a cell: in `d` directions the bill for an own volume `b^d` and the own time `N`. -/
def factor (N b : ℝ) (k : ℤ) : ℝ := N * b ^ k

/-- The number of a link: `n` units through a face `b^(d-1)` have the density `(n/b^(d-1))²`. -/
theorem number_factor {b : ℝ} (hb : b ≠ 0) (N : ℝ) (d : ℤ) (n : ℝ) : N * b ^ d * (n / b ^ (d - 1)) ^ 2 = factor N b (2 - d) * n ^ 2 := by
  rw [factor, div_pow, ← zpow_natCast (b ^ (d - 1)), ← zpow_mul]
  have : b ^ (2 - d) = b ^ d / b ^ ((d - 1) * (2 : ℕ)) := by rw [← zpow_sub₀ hb]; congr 1; push_cast; ring
  rw [this]; ring

/-- The flux of a loop: a phase `θ` over the face `b²` of the loop has the density `(θ/b²)²`. -/
theorem flux_factor {b : ℝ} (hb : b ≠ 0) (N : ℝ) (d : ℤ) (θ : ℝ) : N * b ^ d * (θ / b ^ (2 : ℤ)) ^ 2 = factor N b (d - 4) * θ ^ 2 := by
  rw [factor, div_pow, ← zpow_natCast (b ^ (2 : ℤ)), ← zpow_mul]
  have : b ^ (d - 4) = b ^ d / b ^ ((2 : ℤ) * (2 : ℕ)) := by rw [← zpow_sub₀ hb]; congr 1
  rw [this]; ring

/-- **The two prices of a link go together exactly in three directions.** -/
theorem together_iff {N b : ℝ} (hN : N ≠ 0) (b0 : 0 < b) (b1 : b ≠ 1) (d : ℤ) : factor N b (2 - d) = factor N b (d - 4) ↔ d = 3 := by
  unfold factor
  rw [mul_right_inj' hN, zpow_right_inj₀ b0 b1]
  omega

/-- **Then both have the factor of a hop**, for each clock and each length. -/
theorem as_a_hop (N : ℝ) {b : ℝ} : factor N b (2 - 3) = N / b ∧ factor N b (3 - 4) = N / b := by
  constructor <;> (unfold factor; norm_num [zpow_neg_one]; rfl)

theorem alpha_is (e c x : ℝ) {h : ℝ} (hh : h ≠ 0) : OneNumber.alpha (e * x) (c * h) = OneNumber.alpha e c * (x / h) := by
  unfold OneNumber.alpha
  by_cases hc : c = 0
  · simp [hc]
  · field_simp

/-- **The pull stays**: with the factor of a hop for both prices, the number `α` of the links is that of an empty place. -/
theorem alpha_stays {e c N b : ℝ} (hN : 0 < N) (hb : 0 < b) : OneNumber.alpha (e * (N / b)) (c * (N / b)) = OneNumber.alpha e c := by
  rw [alpha_is e c _ (by positivity), div_self (by positivity), mul_one]

/-- **Light keeps the speed of a hop and the pull stays, exactly if number and flux both go as a hop.** `h` is the factor of a hop, `x` that of the number and `y` that of the flux. -/
theorem links_follow {e b c h x y : ℝ} (he : 0 < e) (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (fast : e * b = 64 * c ^ 2) :
    ((e * x) * (b * y) = 64 * (c * h) ^ 2 ∧ OneNumber.alpha (e * x) (c * h) = OneNumber.alpha e c) ↔ x = h ∧ y = h := by
  have a0 : OneNumber.alpha e c ≠ 0 := by unfold OneNumber.alpha; positivity
  have eb : e * b ≠ 0 := (mul_pos he hb).ne'
  have s : (e * x) * (b * y) = 64 * (c * h) ^ 2 ↔ x * y = h ^ 2 := by
    rw [show (e * x) * (b * y) = e * b * (x * y) by ring, show 64 * (c * h) ^ 2 = e * b * h ^ 2 by rw [fast]; ring, mul_right_inj' eb]
  have t : OneNumber.alpha (e * x) (c * h) = OneNumber.alpha e c ↔ x = h := by
    rw [alpha_is e c x hh.ne', mul_eq_left₀ a0, div_eq_one_iff_eq hh.ne']
  rw [s, t]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨rfl, mul_left_cancel₀ hh.ne' (by rw [p, sq])⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨(sq _).symm, rfl⟩

/-- The part of light that is sent back where the impedance of the links goes from `z` to `z'`. -/
def echo (z z' : ℝ) : ℝ := ((z' - z) / (z' + z)) ^ 2

/-- The impedance of the links: the root of the price of the number over that of the flux. -/
def impedance (e b : ℝ) : ℝ := √(e / b)

/-- **Nothing is sent back at a loaded place, exactly if number and flux go alike.** -/
theorem no_echo {e b x y : ℝ} (he : 0 < e) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) : echo (impedance e b) (impedance (e * x) (b * y)) = 0 ↔ x = y := by
  have z : 0 < impedance e b := Real.sqrt_pos.2 (by positivity)
  have z' : 0 < impedance (e * x) (b * y) := Real.sqrt_pos.2 (by positivity)
  rw [echo, sq_eq_zero_iff, div_eq_zero_iff, or_iff_left (by linarith), sub_eq_zero]
  unfold impedance
  rw [Real.sqrt_inj (by positivity) (by positivity), div_eq_div_iff (by positivity) hb.ne', show e * x * b = e * b * x by ring, show e * (b * y) = e * b * y by ring, mul_right_inj' (mul_pos he hb).ne']

/-- One over the pull far away, for the price part `β` of the links, a lattice number `c₀`, and light matter of the mass `m b` in prices of a hop. -/
def farInverse (β c₀ s m b : ℝ) : ℝ := β + c₀ + s * Real.log (1 / (m * b))

/-- **With a kept price of the links the pull far away drifts.** -/
theorem far_drifts {β c₀ s m b b' : ℝ} (hm : 0 < m) (hb : 0 < b) (hb' : 0 < b') : farInverse β c₀ s m b' - farInverse β c₀ s m b = -s * Real.log (b' / b) := by
  unfold farInverse
  rw [Real.log_div one_ne_zero (by positivity), Real.log_div one_ne_zero (by positivity), Real.log_mul hm.ne' hb'.ne', Real.log_mul hm.ne' hb.ne', Real.log_div hb'.ne' hb.ne']
  ring

/-- **It stays exactly if the price of the links follows.** -/
theorem price_follows {β β' c₀ s m b b' : ℝ} (hm : 0 < m) (hb : 0 < b) (hb' : 0 < b') : farInverse β' c₀ s m b' = farInverse β c₀ s m b ↔ β' = β + s * Real.log (b' / b) := by
  have d := far_drifts (β := β) (c₀ := c₀) (s := s) hm hb hb'
  have e : farInverse β' c₀ s m b' = farInverse β c₀ s m b' + (β' - β) := by unfold farInverse; ring
  constructor <;> intro h <;> linarith

/-! ## 4. A record there -/

/-- The rate of a wave along an axis: a hop has the factor `N/b` and rest has `N`. -/
def loaded (N b m q : ℝ) : ℝ := N / b * omega (m * b) q

/-- **The clock of a record at rest has the factor `N`.** -/
theorem clock_is {N b m : ℝ} (hb : 0 < b) (hm : 0 ≤ m) : loaded N b m 0 = N * m := by
  rw [loaded, axis_rate]
  simp [square, Real.sqrt_sq (mul_nonneg hm hb.le)]
  field_simp

/-- **No wave of light breaks up there**, for each mass. -/
theorem light_whole {N b m k q : ℝ} (hN : 0 < N) (hb : 0 < b) (hm : 0 < m) (h0 : 0 ≤ k) (h1 : k ≤ Real.pi) : N / b * lightRate k < loaded N b m q + loaded N b m (k - q) := by
  rw [loaded, loaded, ← mul_add]
  exact mul_lt_mul_of_pos_left (equal_whole (mul_pos hm hb) h0 h1) (by positivity)

/-- **The shortest wave against the wave at rest** has the length of a cell in it. -/
theorem band_ratio {N b m : ℝ} (hN : 0 < N) (hb : 0 < b) (hm : 0 < m) : loaded N b m Real.pi / loaded N b m 0 = 1 + 16 / (m * b) := by
  have h : loaded N b m Real.pi = N / b * (m * b + 16) := by
    rw [loaded, axis_rate]
    simp only [square, Real.sin_pi, Real.cos_pi]
    rw [show 32 * (0 : ℝ) ^ 2 + (m * b + 8 * (1 - -1)) ^ 2 = (m * b + 16) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [h, clock_is hb hm.le]; field_simp

/-- **So the length can be seen.** -/
theorem scale_seen {N b N' b' m : ℝ} (hN : 0 < N) (hb : 0 < b) (hN' : 0 < N') (hb' : 0 < b') (hm : 0 < m) :
    loaded N b m Real.pi / loaded N b m 0 = loaded N' b' m Real.pi / loaded N' b' m 0 ↔ b = b' := by
  rw [band_ratio hN hb hm, band_ratio hN' hb' hm, add_right_inj, div_eq_div_iff (by positivity) (by positivity)]
  constructor
  · intro h; have := mul_left_cancel₀ (mul_pos (by norm_num : (0 : ℝ) < 16) hm).ne' (show 16 * m * b' = 16 * m * b by linarith); exact this.symm
  · rintro rfl; ring

/-- **With fine hops nothing of the length is left.** `1/x` is the length of a cell and `p/x` the turn for a hop, so large `x` are fine hops. The rate is taken in own time. -/
theorem blind_when_fine {N : ℝ} (hN : 0 < N) (m : ℝ) {p : ℝ} (hp : p ≠ 0) : Tendsto (fun x : ℝ => loaded N (1 / x) m (p / x) / N) atTop (𝓝 (√(32 * p ^ 2 + m ^ 2))) := by
  have z : Tendsto (fun x : ℝ => p / x) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with x hx using div_ne_zero hp hx.ne'
  have s := (RestAndInertia.sin_part.comp z).const_mul p
  have c := (RestAndInertia.cos_part.comp z).mul ((tendsto_const_nhds (x := p ^ 2)).div_atTop (tendsto_id (α := ℝ)))
  rw [mul_one] at s
  rw [mul_zero] at c
  have t := (((s.pow 2).const_mul 32).add (((c.const_mul 8).const_add m).pow 2)).sqrt
  rw [mul_zero, add_zero] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have r : loaded N (1 / x) m (p / x) / N = √(square (m * (1 / x)) (p / x) * x ^ 2) := by
    rw [Real.sqrt_mul (by unfold square; positivity), Real.sqrt_sq hx.le, loaded, axis_rate]; field_simp
  rw [r]
  congr 1
  simp only [Function.comp_apply, id, square]
  field_simp

/-- The bill of a record in a tick at the depth `φ`, with `N = e^(−φ)` and `b = e^φ`: `k` is its motion and `r` its rest. -/
def bill (r k φ : ℝ) : ℝ := √((Real.exp (-φ) ^ 2 * k) ^ 2 + (Real.exp (-φ) * r) ^ 2)

/-- **How the bill goes with the depth.** Motion counts twice. -/
theorem response {r k φ : ℝ} (h : 0 < bill r k φ) : HasDerivAt (bill r k) (-(bill r k φ + (Real.exp (-φ) ^ 2 * k) ^ 2 / bill r k φ)) φ := by
  have e : HasDerivAt (fun φ : ℝ => Real.exp (-φ)) (-Real.exp (-φ)) φ := by simpa using (hasDerivAt_neg φ).exp
  have a := (((e.pow 2).mul_const k).pow 2).add ((e.mul_const r).pow 2)
  have sq : 0 < (Real.exp (-φ) ^ 2 * k) ^ 2 + (Real.exp (-φ) * r) ^ 2 := Real.sqrt_pos.1 h
  refine (a.sqrt sq.ne').congr_deriv ?_
  have s : bill r k φ ^ 2 = (Real.exp (-φ) ^ 2 * k) ^ 2 + (Real.exp (-φ) * r) ^ 2 := Real.sq_sqrt sq.le
  have b0 := h.ne'
  change _ / (2 * bill r k φ) = _
  rw [div_eq_iff (by positivity)]
  have : -(bill r k φ + (Real.exp (-φ) ^ 2 * k) ^ 2 / bill r k φ) * (2 * bill r k φ) = -2 * (bill r k φ ^ 2 + (Real.exp (-φ) ^ 2 * k) ^ 2) := by field_simp
  rw [this, s]; push_cast; simp only [Pi.pow_apply]; ring

theorem response_light {k φ : ℝ} (hk : 0 < k) : bill 0 k φ + (Real.exp (-φ) ^ 2 * k) ^ 2 / bill 0 k φ = 2 * bill 0 k φ := by
  have b : bill 0 k φ = Real.exp (-φ) ^ 2 * k := by
    unfold bill; rw [mul_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by positivity)]
  have : 0 < Real.exp (-φ) ^ 2 * k := by positivity
  rw [b]; field_simp; ring

/-! ## 5. What holds the clock and the length -/

open E8Action.LinearGravity

/-- A change `α` of the logarithm of the clock and `β` of that of the length. -/
def ripple (α β : ℝ) : Ripple := fun i j => if i = j then (if i = 0 then -2 * α else 2 * β) else 0

/-- **The bill of clock and length.** -/
theorem both_bill (p : Vector) (α β : ℝ) : cost 1 (-2) 2 (-1) (signs (-1)) p (ripple α β) = 24 * β ^ 2 * p 0 ^ 2 - 8 * (β * (2 * α + β)) * (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) := by
  simp [cost, pSq, hSq, trace, pMul, pHp, signs, ripple, Fin.sum_univ_four]; ring

/-- **At rest the bill is a product.** `N b³/b²` is the count for a difference of one hop, and `x'`, `y'` are the slopes of `√b` and `N √b`. -/
theorem product {N b : ℝ → ℝ} {N' b' x : ℝ} (hN : 0 < N x) (hb : 0 < b x) (dN : HasDerivAt N N' x) (db : HasDerivAt b b' x) :
    ∃ s t, HasDerivAt (fun x => √(b x)) s x ∧ HasDerivAt (fun x => N x * √(b x)) t x ∧
      N x * b x ^ 3 / b x ^ 2 * (b' / b x * (2 * (N' / N x) + b' / b x)) = 4 * (s * t) := by
  have r := Real.sqrt_pos.2 hb
  have q : √(b x) ^ 2 = b x := Real.sq_sqrt hb.le
  refine ⟨_, _, db.sqrt hb.ne', dN.mul (db.sqrt hb.ne'), ?_⟩
  field_simp
  rw [q]
  ring

/-- The round solution of General Relativity, alike in all directions: clock and length at the depth `φ = μ/r`. -/
def clockGR (φ : ℝ) : ℝ := (1 - φ / 2) / (1 + φ / 2)
def lengthGR (φ : ℝ) : ℝ := (1 + φ / 2) ^ 2

/-- **The exact round solution is of this form**: `√b` and `N √b` are both one plus a multiple of `φ`. -/
theorem round {φ : ℝ} (h0 : 0 ≤ φ) : √(lengthGR φ) = 1 + φ / 2 ∧ clockGR φ * √(lengthGR φ) = 1 - φ / 2 := by
  have e : √(lengthGR φ) = 1 + φ / 2 := by rw [lengthGR, Real.sqrt_sq (by linarith)]
  refine ⟨e, ?_⟩
  rw [e, clockGR, div_mul_cancel₀ _ (by linarith)]

/-- **Read by the area of the shell** the square of the clock is one less a used share, and this share goes as one over the new radius `r b`. -/
theorem chart {φ : ℝ} (h0 : 0 ≤ φ) : clockGR φ ^ 2 = 1 - 2 * φ / lengthGR φ := by
  have : 1 + φ / 2 ≠ 0 := by positivity
  rw [clockGR, lengthGR]; field_simp; ring

/-- **With clock and length tied by `N b = 1`** the bill is that of one depth. -/
theorem tied (p : Vector) (d : ℝ) : cost 1 (-2) 2 (-1) (signs (-1)) p (ripple (-d) d) = 8 * d ^ 2 * (3 * p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) := by
  rw [both_bill]; ring

/-- The two laws part: clock times length is one for a tie, and not for the round solution. -/
theorem parts {φ : ℝ} (h0 : 0 < φ) : clockGR φ * lengthGR φ ≠ 1 := by
  have k : 1 + φ / 2 ≠ 0 := by positivity
  have : clockGR φ * lengthGR φ = 1 - φ ^ 2 / 4 := by unfold clockGR lengthGR; field_simp; ring
  rw [this]
  have : 0 < φ ^ 2 := by positivity
  linarith

/-- **The tie as an outcome.** The part `β (2α + β)` of the bill has no first change with the length exactly if `α = −β`. -/
theorem outcome (α β : ℝ) : HasDerivAt (fun β => β * (2 * α + β)) (2 * (α + β)) β ∧ (2 * (α + β) = 0 ↔ α = -β) := by
  refine ⟨((hasDerivAt_id β).mul ((hasDerivAt_id β).const_add (2 * α))).congr_deriv (by simp; ring), ?_⟩
  constructor <;> intro h <;> linarith

/-- **The bend of light by the tie.** A slow thing falls by the change `n β` of the clock, and light by that of `b/N`, which is `(1 + n) β`. The measured ratio is two. -/
theorem bend_by_tie {n β : ℝ} (hn : 0 < n) (hβ : β ≠ 0) : (β - -(n * β)) / (n * β) = 2 ↔ n = 1 := by
  rw [div_eq_iff (by positivity)]
  constructor
  · intro h
    have : β * (n - 1) = 0 := by linear_combination -h
    linarith [(mul_eq_zero.1 this).resolve_left hβ]
  · rintro rfl; ring

/-! ## 6. Two loads at one site -/

open E8Action.WeakField in
/-- **The order does not matter** for two loads that take from one capacity. -/
theorem order_free {ν a c : ℝ} (hν : ν ≠ 0) (ha : ν - a ≠ 0) (hc : ν - c ≠ 0) :
    clockSpeed ν a * clockSpeed (ν - a) c = clockSpeed ν (a + c) ∧ clockSpeed ν c * clockSpeed (ν - c) a = clockSpeed ν (a + c) := by
  constructor <;> (unfold clockSpeed; field_simp; ring)

open E8Action.WeakField in
/-- **And the shares do not multiply.** -/
theorem shared_defect {ν : ℝ} (hν : ν ≠ 0) (a c : ℝ) : clockSpeed ν a * clockSpeed ν c - clockSpeed ν (a + c) = a * c / ν ^ 2 := by
  unfold clockSpeed; field_simp; ring

end E8Transitions.LoadedSite
