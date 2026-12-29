import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import E8Action.TriangleTime

/-!
# A link with a rate

The smallest rule that moves the phase on a link keeps a second number on it, the rate. At each update the phase gains the rate, and the rate loses `g` times
the variation of the triangle cost. `g` is the price of a triangle against the price of a rate. This module shows what such a rule does, for every `g`. **It does not derive the
rate, or `g`.** No record in the repo is the rate of a link: there the links are controls (`Machine.NativePacketUpdate`), and the updates move carriers.

**For any links, triangles and sites** (`C` takes links to triangles, `d` sites to links, and `C d = 0`).
* `step_back`: the rule loses nothing. `step_frame`: it does not see a change of the local frames.
* `charge_kept`: the net rate out of each site is kept, whatever `g` is. `closed_surface`: so the rate summed over the links that leave a region is kept too.
* `pair_kept`: for two fields, `A E' − E A'` summed over all links is kept. `pair_surface`: over a part of the links it changes only by the triangles that the
  surface of the part cuts. For a wave and its quarter turn this counts the wave. It is what a closed surface can measure.
* `energy_kept`, `rate_bounded`: a square is kept, and the rate stays bounded if `g` times the largest value of the cost is below `4`.

**On the slice of D₄** (six links for each site, eight triangles).
* `cost_wave`: light along an axis is the field read at the middle of each link. Its cost is `4 (1 − cos h)`, with `h` half the phase for each hop.
  `light`: it moves if `1 − cos ω = 2 g (1 − cos h)`. The two directions across the axis are free: two transverse waves.
* `cost_top`: another pattern costs `8`. `top_runs`: so for `g ≥ 1/2` a field runs away. `tetrahedron` is the reason why no pattern costs more.
* `slow`: for `g < 1/2` light along an axis goes less than half a hop for each update.

So persistence allows every `g` below `1/2`. It gives a ceiling for light, half a hop, and not the hop for each tick that `E8Transitions.Redshift.front` uses.
-/

noncomputable section
open Matrix Finset
namespace E8Action.LinkRate

section General
variable {P L X : Type*} [Fintype P] [Fintype L] [Fintype X] (C : Matrix P L ℝ) (d : Matrix L X ℝ) (g : ℝ)

/-- The variation of the triangle cost. -/
def pull (A : L → ℝ) : L → ℝ := Cᵀ *ᵥ (C *ᵥ A)

/-- One update of the phases and the rates. -/
def step (s : (L → ℝ) × (L → ℝ)) : (L → ℝ) × (L → ℝ) := (s.1 + s.2, s.2 - g • pull C (s.1 + s.2))

/-- **Nothing is lost.** -/
theorem step_back (s : (L → ℝ) × (L → ℝ)) :
    ((step C g s).1 - ((step C g s).2 + g • pull C (step C g s).1), (step C g s).2 + g • pull C (step C g s).1) = s := by
  ext <;> simp [step]

theorem step_injective : Function.Injective (step C g) := by
  intro s t h
  rw [← step_back C g s, ← step_back C g t, h]

/-- **A change of frames is not seen.** -/
theorem step_frame (h : C * d = 0) (χ : X → ℝ) (s : (L → ℝ) × (L → ℝ)) :
    step C g (s.1 + d *ᵥ χ, s.2) = ((step C g s).1 + d *ᵥ χ, (step C g s).2) := by
  have e : pull C (s.1 + d *ᵥ χ + s.2) = pull C (s.1 + s.2) := by
    unfold pull
    rw [show s.1 + d *ᵥ χ + s.2 = (s.1 + s.2) + d *ᵥ χ by abel, mulVec_add, mulVec_mulVec, h, zero_mulVec, add_zero]
  simp only [step, e]
  ext <;> simp; ring

omit [Fintype X] in
/-- **The charge at each site is kept.** -/
theorem charge_kept (h : C * d = 0) (s : (L → ℝ) × (L → ℝ)) : dᵀ *ᵥ (step C g s).2 = dᵀ *ᵥ s.2 := by
  have t : dᵀ * Cᵀ = 0 := by rw [← transpose_mul, h, transpose_zero]
  unfold step pull
  rw [mulVec_sub, mulVec_smul, mulVec_mulVec _ dᵀ Cᵀ, t, zero_mulVec, smul_zero, sub_zero]

omit [Fintype X] in
/-- **The charge in a region is the rate through its surface.** Links with both ends inside, or none, do not count. -/
theorem closed_surface (E : L → ℝ) (R : Finset X) :
    ∑ x ∈ R, (dᵀ *ᵥ E) x = ∑ l with ∑ x ∈ R, d l x ≠ 0, (∑ x ∈ R, d l x) * E l := by
  rw [sum_filter_of_ne fun l _ h => left_ne_zero_of_mul h]
  simp only [mulVec, dotProduct, transpose_apply, sum_mul]
  exact sum_comm

/-- The pairing of two fields over a part of the links. -/
def pair (V : Finset L) (s t : (L → ℝ) × (L → ℝ)) : ℝ := ∑ l ∈ V, (s.1 l * t.2 l - s.2 l * t.1 l)

/-- The part of a triangle's phase that comes from `V`. -/
def part (V : Finset L) (A : L → ℝ) (p : P) : ℝ := ∑ l ∈ V, C p l * A l

/-- **The local balance.** -/
theorem pair_step (V : Finset L) (s t : (L → ℝ) × (L → ℝ)) :
    pair V (step C g s) (step C g t) = pair V s t -
      g * ∑ p, (part C V (s.1 + s.2) p * (C *ᵥ (t.1 + t.2)) p - part C V (t.1 + t.2) p * (C *ᵥ (s.1 + s.2)) p) := by
  have m (A B : L → ℝ) : ∑ l ∈ V, A l * pull C B l = ∑ p, part C V A p * (C *ᵥ B) p := by
    simp only [pull, mulVec, dotProduct, transpose_apply, part, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun _ _ => by ring
  rw [sum_sub_distrib, ← m, ← m]
  unfold pair
  rw [← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  simp only [step, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

open Classical in
/-- **Only the triangles that the surface cuts count.** -/
theorem pair_surface (V : Finset L) (s t : (L → ℝ) × (L → ℝ)) :
    pair V (step C g s) (step C g t) = pair V s t -
      g * ∑ p with (∃ l ∈ V, C p l ≠ 0) ∧ ∃ l ∉ V, C p l ≠ 0,
        (part C V (s.1 + s.2) p * (C *ᵥ (t.1 + t.2)) p - part C V (t.1 + t.2) p * (C *ᵥ (s.1 + s.2)) p) := by
  rw [pair_step, sum_filter_of_ne]
  intro p _ h
  by_contra n
  refine h ?_
  rw [not_and_or] at n
  push Not at n
  rcases n with n | n
  · have z (A : L → ℝ) : part C V A p = 0 := sum_eq_zero fun l hl => by rw [n l hl, zero_mul]
    rw [z, z]; ring
  · have z (A : L → ℝ) : part C V A p = (C *ᵥ A) p := by
      unfold part mulVec dotProduct
      exact sum_subset (subset_univ V) fun l _ hl => by rw [n l hl, zero_mul]
    rw [z, z]; ring

open Classical in
theorem pair_kept (s t : (L → ℝ) × (L → ℝ)) : pair univ (step C g s) (step C g t) = pair univ s t := by
  rw [pair_surface, filter_false_of_mem, sum_empty, mul_zero, sub_zero]
  rintro p - ⟨-, l, hl, -⟩
  exact hl (mem_univ l)

/-- The kept square. -/
def energy (s : (L → ℝ) × (L → ℝ)) : ℝ :=
  s.2 ⬝ᵥ s.2 + g * ((C *ᵥ s.1) ⬝ᵥ (C *ᵥ s.1) + (C *ᵥ s.1) ⬝ᵥ (C *ᵥ s.2))

theorem energy_kept (s : (L → ℝ) × (L → ℝ)) : energy C g (step C g s) = energy C g s := by
  have m (A B : L → ℝ) : A ⬝ᵥ pull C B = (C *ᵥ A) ⬝ᵥ (C *ᵥ B) := by
    unfold pull; rw [dotProduct_mulVec, vecMul_transpose]
  have c (a b : P → ℝ) : a ⬝ᵥ b = b ⬝ᵥ a := dotProduct_comm _ _
  have c' (a b : L → ℝ) : a ⬝ᵥ b = b ⬝ᵥ a := dotProduct_comm _ _
  simp only [energy, step]
  set B := s.1 + s.2 with hB
  have a : s.1 = B - s.2 := by rw [hB]; abel
  rw [a]
  simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, m, c' (pull C B) s.2]
  rw [c (C *ᵥ s.2) (C *ᵥ B), c (C *ᵥ B) (C *ᵥ pull C B)]
  ring

/-- **The rate stays bounded** if the cost of a field is at most `Λ` times its square and `g Λ < 4`. -/
theorem rate_bounded {Λ : ℝ} (hg : 0 ≤ g) (hΛ : ∀ a : L → ℝ, (C *ᵥ a) ⬝ᵥ (C *ᵥ a) ≤ Λ * (a ⬝ᵥ a)) (h : g * Λ < 4)
    (s : (L → ℝ) × (L → ℝ)) (n : ℕ) :
    ((step C g)^[n] s).2 ⬝ᵥ ((step C g)^[n] s).2 ≤ energy C g s / (1 - g * Λ / 4) := by
  have k : energy C g ((step C g)^[n] s) = energy C g s := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', energy_kept, ih]
  rw [le_div_iff₀ (by linarith), ← k]
  set u := (step C g)^[n] s
  have q : 0 ≤ (C *ᵥ u.1 + (1 / 2 : ℝ) • C *ᵥ u.2) ⬝ᵥ (C *ᵥ u.1 + (1 / 2 : ℝ) • C *ᵥ u.2) := sum_nonneg fun i _ => mul_self_nonneg _
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul] at q
  rw [dotProduct_comm (C *ᵥ u.2) (C *ᵥ u.1)] at q
  have b := hΛ u.2
  unfold energy
  nlinarith [mul_le_mul_of_nonneg_left b hg, mul_nonneg hg q]

end General

/-! ## The slice -/

abbrev Place := Fin 3 → ℤ

/-- The twelve links of the slice. -/
def slice : List Place := [![1, 1, 0], ![1, -1, 0], ![-1, 1, 0], ![-1, -1, 0], ![1, 0, 1], ![1, 0, -1], ![-1, 0, 1], ![-1, 0, -1], ![0, 1, 1], ![0, 1, -1], ![0, -1, 1], ![0, -1, -1]]

theorem slice_is_still : (TriangleTime.links.filter fun r => r 0 = 0) = slice.map fun r => ![0, r 0, r 1, r 2] := by decide +kernel

def near (r : Place) : List Place := slice.filter fun b => r 0 * b 0 + r 1 * b 1 + r 2 * b 2 = 1

/-- The variation of the triangle cost at a link. -/
def cost (θ : Place → Place → ℝ) (x r : Place) : ℝ := ((near r).map fun b => θ x r + θ (x + r) (b - r) - θ x b).sum

/-- A history that obeys the rule. The rate is the change of the phase. -/
def Moves (g : ℝ) (A : ℕ → Place → Place → ℝ) : Prop :=
  ∀ n x, ∀ r ∈ slice, A (n + 2) x r - 2 * A (n + 1) x r + A n x r = -g * cost (A (n + 1)) x r

/-- Light along the first axis, with the direction `(p, q)` across it. It is read at the middle of the link. -/
def wave (p q h φ : ℝ) (x r : Place) : ℝ := (p * r 1 + q * r 2) * Real.cos (h * (2 * x 0 + r 0) + φ)

theorem cost_wave (p q h φ : ℝ) (x : Place) : ∀ r ∈ slice, cost (wave p q h φ) x r = 4 * (1 - Real.cos h) * wave p q h φ x r := by
  simp only [slice, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  set y := h * (2 * x 0) + φ with hy
  have c0 : Real.cos (h * (2 * x 0 + 0) + φ) = Real.cos y := by rw [hy]; ring_nf
  have c1 : Real.cos (h * (2 * x 0 + 1) + φ) = Real.cos y * Real.cos h - Real.sin y * Real.sin h := by
    rw [← Real.cos_add, hy]; ring_nf
  have c2 : Real.cos (h * (2 * x 0 + -1) + φ) = Real.cos y * Real.cos h + Real.sin y * Real.sin h := by
    rw [← Real.cos_sub, hy]; ring_nf
  have d1 : Real.cos (h * (2 * (x 0 + 1) + -1) + φ) = Real.cos y * Real.cos h - Real.sin y * Real.sin h := by
    rw [← Real.cos_add, hy]; ring_nf
  have d2 : Real.cos (h * (2 * (x 0 + -1) + 1) + φ) = Real.cos y * Real.cos h + Real.sin y * Real.sin h := by
    rw [← Real.cos_sub, hy]; ring_nf
  have e1 : Real.cos (h * (2 * (x 0 + 1)) + φ) = Real.cos y * (2 * Real.cos h ^ 2 - 1) - Real.sin y * (2 * Real.sin h * Real.cos h) := by
    rw [← Real.cos_two_mul, ← Real.sin_two_mul, ← Real.cos_add, hy]; ring_nf
  have e2 : Real.cos (h * (2 * (x 0 + -1)) + φ) = Real.cos y * (2 * Real.cos h ^ 2 - 1) + Real.sin y * (2 * Real.sin h * Real.cos h) := by
    rw [← Real.cos_two_mul, ← Real.sin_two_mul, ← Real.cos_sub, hy]; ring_nf
  have sq := Real.sin_sq_add_cos_sq h
  simp only [add_zero] at c0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp [cost, near, slice, wave, c0, c1, c2, d1, d2, e1, e2]
    try ring_nf

/-- **How light moves.** -/
theorem light (p q h ω φ g : ℝ) (k : 1 - Real.cos ω = 2 * g * (1 - Real.cos h)) :
    Moves g fun n => wave p q h (φ - ω * n) := by
  intro n x r hr
  dsimp only
  rw [cost_wave p q h _ x r hr]
  unfold wave
  push_cast
  set y := h * (2 * x 0 + r 0) + (φ - ω * (n + 1)) with hy
  have a : Real.cos (h * (2 * x 0 + r 0) + (φ - ω * (n + 2))) = Real.cos y * Real.cos ω + Real.sin y * Real.sin ω := by
    rw [← Real.cos_sub, hy]; ring_nf
  have b : Real.cos (h * (2 * x 0 + r 0) + (φ - ω * n)) = Real.cos y * Real.cos ω - Real.sin y * Real.sin ω := by
    rw [← Real.cos_add, hy]; ring_nf
  rw [a, b]
  linear_combination (-(2 * (p * r 1 + q * r 2) * Real.cos y)) * k

/-- **Light goes less than half a hop for each update.** `2 h` is the phase for each hop. -/
theorem slow {g h ω : ℝ} (g1 : g < 1 / 2) (h0 : 0 < h) (h1 : h ≤ Real.pi) (w1 : ω ≤ Real.pi)
    (k : 1 - Real.cos ω = 2 * g * (1 - Real.cos h)) : ω < h := by
  by_contra c
  have a : Real.cos ω ≤ Real.cos h := Real.cos_le_cos_of_nonneg_of_le_pi h0.le w1 (not_lt.1 c)
  have b : Real.cos h < 1 := by
    rw [← Real.cos_zero]; exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h1 h0
  nlinarith

/-- The pattern of greatest cost. It is the same at every site. -/
def top (r : Place) : ℝ := r 0 * (r 2 ^ 2 - r 1 ^ 2)

theorem cost_top (u : ℝ) (x : Place) : ∀ r ∈ slice, cost (fun _ r => u * top r) x r = 8 * (u * top r) := by
  simp only [slice, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp [cost, near, slice, top]
    try ring

/-- The size of the pattern after `n` updates, and its rate. -/
def run (g : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | n + 1 => ((run g n).1 + (run g n).2, (run g n).2 - 8 * g * ((run g n).1 + (run g n).2))

/-- **From `g = 1/2` on, a field runs away.** -/
theorem top_runs {g : ℝ} (hg : 1 / 2 ≤ g) : (Moves g fun n _ r => (run g n).1 * top r) ∧ ∀ n : ℕ, (n : ℝ) ≤ |(run g n).1| := by
  constructor
  · intro n x r hr
    dsimp only
    rw [cost_top _ x r hr]
    simp only [run]; ring
  · have key (n : ℕ) : (n : ℝ) ≤ (-1) ^ n * -(run g n).1 ∧ 1 ≤ (-1) ^ n * (2 * (run g n).1 + (run g n).2) := by
      induction n with
      | zero => simp [run]
      | succ n ih =>
        obtain ⟨a, b⟩ := ih
        have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
        simp only [run, pow_succ]
        push_cast
        constructor
        · nlinarith
        · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ g - 1 / 2) (by linarith : (0:ℝ) ≤ (-1) ^ n * -(run g n).1 + (-1) ^ n * (2 * (run g n).1 + (run g n).2))]
    intro n
    have := (key n).1
    have e : |(-1 : ℝ) ^ n| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
    calc (n : ℝ) ≤ (-1) ^ n * -(run g n).1 := this
      _ ≤ |(-1) ^ n * -(run g n).1| := le_abs_self _
      _ = _ := by rw [abs_mul, e, one_mul, abs_neg]

/-- **On a tetrahedron the four triangles cost at most four times the six links.** The slice is made of tetrahedra: each triangle is in one, each link in two. -/
theorem tetrahedron (a b c u v w : ℝ) : (a + u - b) ^ 2 + (b + v - c) ^ 2 + (a + w - c) ^ 2 + (u + v - w) ^ 2 ≤
    4 * (a ^ 2 + b ^ 2 + c ^ 2 + u ^ 2 + v ^ 2 + w ^ 2) := by
  nlinarith [sq_nonneg (a + b + c), sq_nonneg (a - u - w), sq_nonneg (b + u - v), sq_nonneg (c + v + w)]

end E8Action.LinkRate
