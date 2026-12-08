import PMAction.MassiveKernel

/-!
# The vertex's combined kernel on the D₄ substrate

**What the substrate computes.** The substrate's one-loop vertex is a sum over the zone of a
product of three substrate propagators: the charged legs at `k + p` and `k + q`, the photon at `k`,
each `1/(symbol + mass²)`. Nothing here assumes a continuum form.

**Combination is a theorem, not an import.** For any positive numbers, a product of reciprocals
is an average of one combined reciprocal (`MassiveKernel.feynman_two` for two factors). It holds
for the substrate's own propagator values, so the weights `u, v, w = 1 − u − v` are a proved
rewriting of the substrate product; they coincide with what the continuum calls Feynman
parameters, and that is the only reason for the name. The three-factor identity
is `feynman_three`, in nested weights `u = xy, v = (1 − x)y, w = 1 − y` (`combined_nested`).

**The one continuum step is the shift.** In the continuum the combined denominator is a quadratic
form, so `ℓ = k + u p + v q` completes the square: `|ℓ|² + Δ` (`combinedC_eq`, exact). On the
substrate `symbol` is not a quadratic form, so the substrate's combined denominator (`combined`)
is not a function of `ℓ` alone. This module bounds that difference pointwise.

* `cube_perturb`: if `B/2 ≤ A ≤ B`, then `|1/A³ − 1/B³| ≤ 24 (B − A)/B⁴`.
* `combinedC_eq`: `u|k+p|² + v|k+q|² + w|k|² + masses = |ℓ|² + Δ` with
  `Δ = u|p|² + v|q|² − |u p + v q|² + u m₁² + v m₂² + w λ²`.
* `combined_gap`: inside the ball (`a²|·|² ≤ 6` for the three legs) the substrate's combined
  denominator is the continuum's up to `(a²/12)(u|k+p|⁴ + v|k+q|⁴ + w|k|⁴)`; the cubes differ by
  `2a²(...)/(|ℓ|² + Δ)⁴`.
* `numer_bound`: `u|k+p|⁴ + v|k+q|⁴ + w|k|⁴ ≤ 8|ℓ|⁴ + 32(|p|² + |q|²)²`.
* `shifted_gap`: `|1/combined³ − 1/(|ℓ|² + Δ)³| ≤ (16a²|ℓ|⁴ + 64a²(|p|² + |q|²)²)/(|ℓ|² + Δ)⁴`.

Integrated over `ℓ`, the first term is at most `16 a² ∫ (|ℓ|² + Δ)⁻²`, the log of
`MassiveKernel.shell_mass_error`; the second is `64 a² (|p|² + |q|²)² ∫ (|ℓ|² + Δ)⁻⁴`, of order
`a²(|p|² + |q|²)²/Δ²`. So the shift costs `O(a² ln(1/(a²Δ)))`, the order of the master integral's
own gap (`MassiveKernel.zone_massive`). The integrated statement (the zone translated by
`u p + v q`) is open (Decay TODO, bridge task B4).
-/

noncomputable section
namespace PMAction.ShiftedKernel
open Real Set PMAction.LeadingLog PMAction.ZoneBound

/-- **Cube perturbation.** If `B/2 ≤ A ≤ B`, then `|1/A³ − 1/B³| ≤ 24 (B − A)/B⁴`. -/
theorem cube_perturb {A B : ℝ} (hB : 0 < B) (hA2 : B / 2 ≤ A) (hAB : A ≤ B) :
    |1 / A ^ 3 - 1 / B ^ 3| ≤ 24 * (B - A) / B ^ 4 := by
  have hA : 0 < A := by linarith
  have hnn : 0 ≤ 1 / A ^ 3 - 1 / B ^ 3 := by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (pow_pos hA 3) (pow_le_pow_left₀ hA.le hAB 3)
  rw [abs_of_nonneg hnn, div_sub_div _ _ (pow_pos hA 3).ne' (pow_pos hB 3).ne',
    div_le_div_iff₀ (mul_pos (pow_pos hA 3) (pow_pos hB 3)) (pow_pos hB 4)]
  have hb : B ^ 2 + B * A + A ^ 2 ≤ 3 * B ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hAB hB.le, mul_le_mul_of_nonneg_left hAB hA.le]
  have hd : 0 ≤ B - A := by linarith
  have h1 : (B - A) * (B ^ 2 + B * A + A ^ 2) ≤ (B - A) * (3 * B ^ 2) :=
    mul_le_mul_of_nonneg_left hb hd
  have h2 : (B / 2) ^ 3 ≤ A ^ 3 := pow_le_pow_left₀ (by linarith) hA2 3
  calc (1 * B ^ 3 - A ^ 3 * 1) * B ^ 4 = ((B - A) * (B ^ 2 + B * A + A ^ 2)) * B ^ 4 := by ring
    _ ≤ ((B - A) * (3 * B ^ 2)) * B ^ 4 := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 24 * (B - A) * ((B / 2) ^ 3 * B ^ 3) := by ring
    _ ≤ 24 * (B - A) * (A ^ 3 * B ^ 3) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (pow_pos hB 3).le)
          (by linarith)

/-- The substrate's three vertex propagators combined with weights `u, v, 1 − u − v`: charged legs
at `k + p` (mass² `m1`) and `k + q` (mass² `m2`), the photon at `k` (regulator `l2`). -/
def combined (a u v m1 m2 l2 : ℝ) (k p q : Fin 4 → ℝ) : ℝ :=
  u * (symbol a (fun i => k i + p i) + m1) + v * (symbol a (fun i => k i + q i) + m2) +
    (1 - u - v) * (symbol a k + l2)

/-- The continuum's combined denominator. -/
def combinedC (u v m1 m2 l2 : ℝ) (k p q : Fin 4 → ℝ) : ℝ :=
  u * (sq4 (fun i => k i + p i) + m1) + v * (sq4 (fun i => k i + q i) + m2) +
    (1 - u - v) * (sq4 k + l2)

/-- The continuum's `Δ` after the shift. -/
def delta (u v m1 m2 l2 : ℝ) (p q : Fin 4 → ℝ) : ℝ :=
  u * sq4 p + v * sq4 q - sq4 (fun i => u * p i + v * q i) + u * m1 + v * m2 + (1 - u - v) * l2

/-- **The shift.** The continuum's combined denominator is `|k + u p + v q|² + Δ`. -/
theorem combinedC_eq (u v m1 m2 l2 : ℝ) (k p q : Fin 4 → ℝ) :
    combinedC u v m1 m2 l2 k p q =
      sq4 (fun i => k i + u * p i + v * q i) + delta u v m1 m2 l2 p q := by
  unfold combinedC delta sq4
  simp only [Fin.sum_univ_four]
  ring

lemma sq4_nonneg (w : Fin 4 → ℝ) : 0 ≤ sq4 w := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **The combined gap.** Inside the ball, the substrate's combined denominator is the
continuum's up to `(a²/12)(u|k+p|⁴ + v|k+q|⁴ + w|k|⁴)`, and the cubes differ accordingly. -/
theorem combined_gap {a u v m1 m2 l2 : ℝ} (ha : 0 < a) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v ≤ 1) (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hl : 0 ≤ l2) {k p q : Fin 4 → ℝ}
    (hk : a ^ 2 * sq4 k ≤ 6) (hkp : a ^ 2 * sq4 (fun i => k i + p i) ≤ 6)
    (hkq : a ^ 2 * sq4 (fun i => k i + q i) ≤ 6)
    (hB : 0 < combinedC u v m1 m2 l2 k p q) :
    |1 / combined a u v m1 m2 l2 k p q ^ 3 - 1 / combinedC u v m1 m2 l2 k p q ^ 3| ≤
      2 * a ^ 2 * (u * sq4 (fun i => k i + p i) ^ 2 + v * sq4 (fun i => k i + q i) ^ 2 +
        (1 - u - v) * sq4 k ^ 2) / combinedC u v m1 m2 l2 k p q ^ 4 := by
  have hs1 := half_le_symbol ha hkp
  have hs2 := half_le_symbol ha hkq
  have hs0 := half_le_symbol ha hk
  have hl1 := symbol_le ha (fun i => k i + p i)
  have hl2 := symbol_le ha (fun i => k i + q i)
  have hl0 := symbol_le ha k
  have hg1 := (symbol_gap ha (fun i => k i + p i)).2
  have hg2 := (symbol_gap ha (fun i => k i + q i)).2
  have hg0 := (symbol_gap ha k).2
  have hw : 0 ≤ 1 - u - v := by linarith
  have hA2 : combinedC u v m1 m2 l2 k p q / 2 ≤ combined a u v m1 m2 l2 k p q := by
    unfold combined combinedC
    nlinarith [mul_le_mul_of_nonneg_left hs1 hu, mul_le_mul_of_nonneg_left hs2 hv,
      mul_le_mul_of_nonneg_left hs0 hw, mul_nonneg hu hm1, mul_nonneg hv hm2, mul_nonneg hw hl]
  have hAB : combined a u v m1 m2 l2 k p q ≤ combinedC u v m1 m2 l2 k p q := by
    unfold combined combinedC
    nlinarith [mul_le_mul_of_nonneg_left hl1 hu, mul_le_mul_of_nonneg_left hl2 hv,
      mul_le_mul_of_nonneg_left hl0 hw]
  have hdiff : combinedC u v m1 m2 l2 k p q - combined a u v m1 m2 l2 k p q ≤
      a ^ 2 / 12 * (u * sq4 (fun i => k i + p i) ^ 2 + v * sq4 (fun i => k i + q i) ^ 2 +
        (1 - u - v) * sq4 k ^ 2) := by
    unfold combined combinedC
    nlinarith [mul_le_mul_of_nonneg_left hg1 hu, mul_le_mul_of_nonneg_left hg2 hv,
      mul_le_mul_of_nonneg_left hg0 hw]
  refine (cube_perturb hB hA2 hAB).trans ?_
  rw [div_le_div_iff_of_pos_right (pow_pos hB 4)]
  linarith

/-- `|u + v|² ≤ 2|u|² + 2|v|²`. -/
lemma sq4_add_le (u v : Fin 4 → ℝ) : sq4 (fun i => u i + v i) ≤ 2 * sq4 u + 2 * sq4 v := by
  unfold sq4
  simp only [Fin.sum_univ_four]
  nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1), sq_nonneg (u 2 - v 2),
    sq_nonneg (u 3 - v 3)]

/-- A bounded combination of the external momenta: `|α p + β q|² ≤ 2(|p|² + |q|²)` for
`α², β² ≤ 1`. -/
lemma dir_bound {α β : ℝ} (hα : α ^ 2 ≤ 1) (hβ : β ^ 2 ≤ 1) (p q : Fin 4 → ℝ) :
    sq4 (fun i => α * p i + β * q i) ≤ 2 * (sq4 p + sq4 q) := by
  have h : sq4 (fun i => α * p i + β * q i) ≤
      2 * sq4 (fun i => α * p i) + 2 * sq4 (fun i => β * q i) := sq4_add_le _ _
  rw [sq4_smul, sq4_smul] at h
  nlinarith [mul_le_mul_of_nonneg_right hα (sq4_nonneg p),
    mul_le_mul_of_nonneg_right hβ (sq4_nonneg q)]

/-- Each leg, written from the shifted momentum `ℓ = k + u p + v q`. -/
lemma leg_bound {u v α β : ℝ} (hα : α ^ 2 ≤ 1) (hβ : β ^ 2 ≤ 1) (k p q c : Fin 4 → ℝ)
    (hc : ∀ i, c i = (k i + u * p i + v * q i) + (α * p i + β * q i)) :
    sq4 c ≤ 2 * sq4 (fun i => k i + u * p i + v * q i) + 4 * (sq4 p + sq4 q) := by
  have e : c = fun i => (fun i => k i + u * p i + v * q i) i +
      (fun i => α * p i + β * q i) i := funext hc
  rw [e]
  have h1 := sq4_add_le (fun i => k i + u * p i + v * q i) (fun i => α * p i + β * q i)
  have h2 := dir_bound hα hβ p q
  linarith

/-- **The numerator in the shifted variable.**
`u|k+p|⁴ + v|k+q|⁴ + w|k|⁴ ≤ 8|ℓ|⁴ + 32(|p|² + |q|²)²` with `ℓ = k + u p + v q`. -/
theorem numer_bound {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 1)
    (k p q : Fin 4 → ℝ) :
    u * sq4 (fun i => k i + p i) ^ 2 + v * sq4 (fun i => k i + q i) ^ 2 +
        (1 - u - v) * sq4 k ^ 2 ≤
      8 * sq4 (fun i => k i + u * p i + v * q i) ^ 2 + 32 * (sq4 p + sq4 q) ^ 2 := by
  have hw : 0 ≤ 1 - u - v := by linarith
  have hu1 : u ≤ 1 := by linarith
  have hv1 : v ≤ 1 := by linarith
  have h1 := leg_bound (u := u) (v := v) (α := 1 - u) (β := -v) (by nlinarith) (by nlinarith)
    k p q (fun i => k i + p i) (fun i => by ring)
  have h2 := leg_bound (u := u) (v := v) (α := -u) (β := 1 - v) (by nlinarith) (by nlinarith)
    k p q (fun i => k i + q i) (fun i => by ring)
  have h0 := leg_bound (u := u) (v := v) (α := -u) (β := -v) (by nlinarith) (by nlinarith)
    k p q k (fun i => by ring)
  have hL := sq4_nonneg (fun i => k i + u * p i + v * q i)
  have hR : 0 ≤ sq4 p + sq4 q := add_nonneg (sq4_nonneg p) (sq4_nonneg q)
  have hs1 := pow_le_pow_left₀ (sq4_nonneg (fun i => k i + p i)) h1 2
  have hs2 := pow_le_pow_left₀ (sq4_nonneg (fun i => k i + q i)) h2 2
  have hs0 := pow_le_pow_left₀ (sq4_nonneg k) h0 2
  nlinarith [mul_le_mul_of_nonneg_left hs1 hu, mul_le_mul_of_nonneg_left hs2 hv,
    mul_le_mul_of_nonneg_left hs0 hw,
    sq_nonneg (2 * sq4 (fun i => k i + u * p i + v * q i) - 4 * (sq4 p + sq4 q))]

/-- **The shifted gap.** With `ℓ = k + u p + v q`, inside the ball the substrate's combined
kernel is the continuum's `1/(|ℓ|² + Δ)³` up to
`(16a²|ℓ|⁴ + 64a²(|p|² + |q|²)²)/(|ℓ|² + Δ)⁴`. -/
theorem shifted_gap {a u v m1 m2 l2 : ℝ} (ha : 0 < a) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v ≤ 1) (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hl : 0 ≤ l2) {k p q : Fin 4 → ℝ}
    (hk : a ^ 2 * sq4 k ≤ 6) (hkp : a ^ 2 * sq4 (fun i => k i + p i) ≤ 6)
    (hkq : a ^ 2 * sq4 (fun i => k i + q i) ≤ 6)
    (hB : 0 < sq4 (fun i => k i + u * p i + v * q i) + delta u v m1 m2 l2 p q) :
    |1 / combined a u v m1 m2 l2 k p q ^ 3 -
        1 / (sq4 (fun i => k i + u * p i + v * q i) + delta u v m1 m2 l2 p q) ^ 3| ≤
      (16 * a ^ 2 * sq4 (fun i => k i + u * p i + v * q i) ^ 2 +
          64 * a ^ 2 * (sq4 p + sq4 q) ^ 2) /
        (sq4 (fun i => k i + u * p i + v * q i) + delta u v m1 m2 l2 p q) ^ 4 := by
  have hB' : 0 < combinedC u v m1 m2 l2 k p q := by rw [combinedC_eq]; exact hB
  have h := combined_gap ha hu hv huv hm1 hm2 hl hk hkp hkq hB'
  rw [combinedC_eq] at h
  refine h.trans ?_
  rw [div_le_div_iff_of_pos_right (pow_pos hB 4)]
  have hn := numer_bound hu hv huv k p q
  nlinarith [mul_le_mul_of_nonneg_left hn (by positivity : (0 : ℝ) ≤ 2 * a ^ 2)]

/-! ## Combining three substrate propagators -/

/-- **Two factors, one squared.** For `C, D > 0`, `∫₀¹ 2y dy / (yD + (1 − y)C)³ = 1/(D²C)`. -/
theorem feynman_sq {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    ∫ y in (0 : ℝ)..1, 2 * y / (y * D + (1 - y) * C) ^ 3 = 1 / (D ^ 2 * C) := by
  have hE : ∀ y ∈ uIcc (0 : ℝ) 1, 0 < y * D + (1 - y) * C := by
    intro y hy
    rw [uIcc_of_le zero_le_one] at hy
    have hm : 0 < min D C := lt_min hD hC
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left D C) hy.1,
      mul_le_mul_of_nonneg_left (min_le_right D C) (sub_nonneg.2 hy.2)]
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ => y ^ 2 / (C * ((y * D + (1 - y) * C) * (y * D + (1 - y) * C))))
        (2 * x / (x * D + (1 - x) * C) ^ 3) x := by
    intro x hx
    have hEx := hE x hx
    have hlin : HasDerivAt (fun y : ℝ => y * D + (1 - y) * C) (1 * D + (0 - 1) * C) x :=
      ((hasDerivAt_id' x).mul_const D).add
        (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).mul_const C)
    have hne : C * ((x * D + (1 - x) * C) * (x * D + (1 - x) * C)) ≠ 0 :=
      mul_ne_zero hC.ne' (mul_pos hEx hEx).ne'
    have h := (hasDerivAt_pow 2 x).div ((hlin.mul hlin).const_mul C) hne
    have := hEx.ne'
    have := hC.ne'
    convert h using 1
    simp only [Pi.mul_apply]
    field_simp
    ring
  have hc : ContinuousOn (fun y : ℝ => 2 * y / (y * D + (1 - y) * C) ^ 3) (uIcc 0 1) :=
    (by fun_prop : Continuous fun y : ℝ => 2 * y).continuousOn.div
      (by fun_prop : Continuous fun y : ℝ => (y * D + (1 - y) * C) ^ 3).continuousOn
      (fun y hy => (pow_pos (hE y hy) 3).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  have := hC.ne'
  have := hD.ne'
  first
    | (field_simp; ring)
    | field_simp

/-- **Three substrate propagators combined.** For `A, B, C > 0`,
`1/(ABC) = ∫₀¹ dx ∫₀¹ dy 2y / (y(xA + (1 − x)B) + (1 − y)C)³`. The weights `u = xy`,
`v = (1 − x)y`, `w = 1 − y` cover the simplex (`combined_nested`). A theorem about positive
numbers: it applies to the substrate's own propagator values. -/
theorem feynman_three {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        2 * y / (y * (x * A + (1 - x) * B) + (1 - y) * C) ^ 3 = 1 / (A * B * C) := by
  have hD : ∀ x ∈ uIcc (0 : ℝ) 1, 0 < x * A + (1 - x) * B := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have hm : 0 < min A B := lt_min hA hB
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left A B) hx.1,
      mul_le_mul_of_nonneg_left (min_le_right A B) (sub_nonneg.2 hx.2)]
  have h : ∀ x ∈ uIcc (0 : ℝ) 1,
      (∫ y in (0 : ℝ)..1, 2 * y / (y * (x * A + (1 - x) * B) + (1 - y) * C) ^ 3) =
        1 / (x * A + (1 - x) * B) ^ 2 * (1 / C) := by
    intro x hx
    rw [feynman_sq hC (hD x hx), one_div_mul_one_div]
  rw [intervalIntegral.integral_congr (g := fun x => 1 / (x * A + (1 - x) * B) ^ 2 * (1 / C)) h,
    intervalIntegral.integral_mul_const, MassiveKernel.feynman_two hA hB, one_div_mul_one_div]

/-- The nested weights are the vertex's: `u = xy`, `v = (1 − x)y`, `w = 1 − y`. -/
theorem combined_nested (a x y m1 m2 l2 : ℝ) (k p q : Fin 4 → ℝ) :
    combined a (x * y) ((1 - x) * y) m1 m2 l2 k p q =
      y * (x * (symbol a (fun i => k i + p i) + m1) +
          (1 - x) * (symbol a (fun i => k i + q i) + m2)) + (1 - y) * (symbol a k + l2) := by
  unfold combined
  ring

end PMAction.ShiftedKernel
