import E8Transitions.OwnScale
import E8Transitions.RestAndInertia

/-!
# How often does a site count?

`OwnScale` has one premise: the bill counts the same for each own volume and own time. A cell with the clock factor `N` and the length `b` then counts `N b³` times in a tick. Let it count `μ` times, with `μ` free. What fixes `μ`?

**1. Three places ask, and each has the same answer.**
* `clock_fixes`: one record at rest, as one record in its own volume, has the bill `m μ/b³` in a tick. That its clock has the factor `N` **is** the statement that this is `N m`. So `μ = N b³`. **For matter this is no premise. It is what "the clock runs at `N`" says of one record.**
* `light_fixes`: light on links that count `μ` times goes as `μ/b⁴`, and what hops as `N/b`. They have one speed exactly if `μ = N b³`. So for light it is the common speed.
* `pull_fixes`: the pull of a load at a fixed number of atoms away is that of an empty place exactly if the bill of a depth counts `N b³` times. That the pull stays is not known here.
* `adds_fixes`: **but there is a reason that does not speak of the pull.** The depths of loads that do not depend on each other add up (`ShareLaw.depth_adds`). Let the bill of a difference go as `w^s` for each hop. Then the sum of two fields with no load there is again such a field, for each two fields, exactly if `s = 0`. This is `μ/b² = 1`, and with `N = 1/w` and `b = w` it is `μ = N b³` (`adds_is`).
* `one_measure`: so if matter, light and depth count alike, all three hold together.

**2. No native work is added** (`native_count`). A cell has `N b³ = w²` own events in a tick (`cell`, for `N = 1/w` and `b = w`). They are not native events, and nothing has to supply them. In its own units a record is smaller in sites and slower in ticks: one own volume for one own update takes `1/(N b³)` of the site ticks of an empty place. **So a site tick does the same work as before, and it is a larger part of an update of the record.** Native operations, updates of a record and own events are three counts, and they agree in an empty place only (found in a review of this library, Codex).

**3. The hops of light in an update** (`hops_fall`). `ρ` of `ParticleSubstrate.HopsPerUpdate` goes as `1/b`. So `ρ` is not one number for all places. A loaded place has fewer hops in an update.

**4. How blind is a record to its scale?** Not exactly. `band_ratio`, `scale_seen`: the shortest wave against the wave at rest has the ratio `1 + 16 f/m`, and this tells `f` (Codex). But `blind_when_fine`: at a fixed own momentum the rate in own time goes to `√(32 p² + m²)` as the hops get fine, with no scale in it. **So that a record can not tell its scale holds as well as hops are fine.** What it sees first is the inertia, `m/(4 f)` (`RestAndInertia`).

**What this rests on.** The two choices for the depth, once for each site tick and once for each own event, are one up to second order around an empty place (`third_order`, Codex). So `E8Action.LinearGravity` can not tell them apart, and what does is that depths add up also where they are not small. `ShareLaw` has this from the premise that loads do not depend on each other. `ClockAndLength`: it belongs to the tie `N b = 1`, and with clock and length both free it does not hold beyond small depths. If it holds, the bill of a change alike everywhere is that of lines (`LoadResponse.in_own_units`, `FreeShare.lines`), and nothing kept from the start is a steady push.

**Premises.** A site has a clock and a length, and both are read by one record. The density of each bill is that of an empty place, in own units.
-/

noncomputable section
namespace E8Transitions.OneMeasure
open Filter Topology

/-! ## 1. Three places that ask -/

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

/-- The law of a depth with no load there, for a bill `w^s` of a difference: the sum `D` of the second differences, and `s/2` times the square of the slope. -/
def free (s D : ℝ) (slope : Fin 3 → ℝ) : ℝ := D + s / 2 * ∑ i, slope i ^ 2

/-- It is the law of least cost for the bill `e^(s φ) φ'²/2` along one direction, up to the factor `e^(s φ)`. -/
theorem free_is {φ φ' : ℝ → ℝ} {φ'' s x : ℝ} (h : ∀ x, HasDerivAt φ (φ' x) x) (h' : HasDerivAt φ' φ'' x) :
    HasDerivAt (fun x => Real.exp (s * φ x) * φ' x) (Real.exp (s * φ x) * (φ'' + s / 2 * φ' x ^ 2) + s * Real.exp (s * φ x) * φ' x ^ 2 / 2) x := by
  refine ((((h x).const_mul s).exp).mul h').congr_deriv ?_
  ring

/-- **Depths add up exactly if the bill of a difference does not go by the depth.** -/
theorem adds_fixes (s : ℝ) : (∀ (D E : ℝ) (p q : Fin 3 → ℝ), free s D p = 0 → free s E q = 0 → free s (D + E) (p + q) = 0) ↔ s = 0 := by
  constructor
  · intro all
    have := all (-(s / 2)) (-(s / 2)) ![1, 0, 0] ![1, 0, 0] (by simp [free, Fin.sum_univ_three]) (by simp [free, Fin.sum_univ_three])
    simp [free, Fin.sum_univ_three] at this
    linarith
  · rintro rfl D E p q h k
    simp only [free, zero_div, zero_mul, add_zero] at h k ⊢
    rw [h, k, add_zero]

/-- For the scale of a load this is one count for each own event. -/
theorem adds_is {w μ : ℝ} (hw : 0 < w) : μ / w ^ 2 = 1 ↔ μ = 1 / w * w ^ 3 := by
  rw [div_eq_one_iff_eq (by positivity)]
  have : 1 / w * w ^ 3 = w ^ 2 := by field_simp
  rw [this]

/-- **One measure for all three.** -/
theorem one_measure {m N b μ : ℝ} (hm : m ≠ 0) (hb : 0 < b) (clock : m * (μ / b ^ 3) = N * m) {g n : ℝ} (hg : g ≠ 0) (hn : n ≠ 0) (hN : 0 < N) :
    μ / b ^ 4 = N / b ∧ depthAt g m n N b μ = depthAt g m n 1 1 1 := by
  have h := (clock_fixes hm hb).1 clock
  exact ⟨(light_fixes hb).2 h, (pull_fixes hg hm hn hN hb (h ▸ by positivity)).2 h⟩

/-! ## 2. The three counts -/

/-- An update of a record takes `1/N` of the ticks of an empty place, and an own volume `1/b³` of the sites. **So one own event takes `1/(N b³)` site ticks**, and a cell has as many own events as `cell` says. -/
theorem native_count {N b : ℝ} (hN : 0 < N) (hb : 0 < b) : 1 / N * (1 / b ^ 3) = 1 / (N * b ^ 3) ∧ 1 / N * (1 / b ^ 3) * (N * b ^ 3) = 1 := by
  constructor <;> field_simp

/-- For the scale of a load, `N = 1/w` and `b = w`, a cell has `w²` own events in a tick. -/
theorem load_count {w : ℝ} (hw : 0 < w) : 1 / w * w ^ 3 = w ^ 2 := by field_simp

/-- **The hops of light in an update** go as one over the length of a cell: `N/b` hops in a tick, and `1/N` ticks in an update. -/
theorem hops_fall {ρ N b : ℝ} (hN : 0 < N) (hb : 0 < b) : ρ * (N / b) * (1 / N) = ρ / b := by field_simp

/-! ## 4. How blind is a record -/

/-- **The shortest wave against the wave at rest.** -/
theorem band_ratio {f m : ℝ} (hf : 0 < f) (hm : 0 < m) : LoadedHop.loaded f m Real.pi / LoadedHop.loaded f m 0 = 1 + 16 * f / m := by
  have a : LoadedHop.loaded f m Real.pi = f * m + 16 * f ^ 2 := by
    unfold LoadedHop.loaded
    rw [Real.sin_pi, Real.cos_pi, mul_zero, zero_pow two_ne_zero, mul_zero, zero_add, Real.sqrt_sq (by nlinarith [mul_pos hf hm, sq_nonneg f])]
    ring
  rw [a, LoadedHop.clock_slows hf.le hm.le]; field_simp

/-- It tells the scale. -/
theorem scale_seen {f g m : ℝ} (hf : 0 < f) (hg : 0 < g) (hm : 0 < m) : LoadedHop.loaded f m Real.pi / LoadedHop.loaded f m 0 = LoadedHop.loaded g m Real.pi / LoadedHop.loaded g m 0 ↔ f = g := by
  rw [band_ratio hf hm, band_ratio hg hm, add_right_inj, div_left_inj' hm.ne', mul_right_inj' (by norm_num)]

/-- **With fine hops nothing of the scale is left.** `p` is the turn for an own length, so `p/x` for a hop, and the rate is taken in own time. The mass in prices of a hop is `m/x`: large `x` are fine hops. -/
theorem blind_when_fine (m : ℝ) {p : ℝ} (hp : p ≠ 0) : Tendsto (fun x : ℝ => LoadedHop.loaded x m (p / x) / x) atTop (𝓝 (√(32 * p ^ 2 + m ^ 2))) := by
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
  have move (A : ℝ) (hA : 0 ≤ A) : √A = √(A * x ^ 2) / x := by
    rw [Real.sqrt_mul hA, Real.sqrt_sq hx.le, mul_div_cancel_right₀ _ hx.ne']
  rw [move _ (by positivity), LoadedHop.loaded]
  congr 2
  simp only [Function.comp_apply, id]
  field_simp

/-! ## What is left open -/

/-- **Two counts of one bill part at the third order.** `q t²` is the bill of a small depth, and `1 + t d` the wait. -/
theorem third_order (t d q : ℝ) : (1 + t * d) ^ 2 * (t ^ 2 * q) - t ^ 2 * q = t ^ 3 * ((2 * d + t * d ^ 2) * q) := by ring

end E8Transitions.OneMeasure
