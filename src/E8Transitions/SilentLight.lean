import E8Transitions.ClockStep

/-!
# Light on the twelve silent roots

`ClockStep`: matter can hop by the twelve slice roots, and then a step can keep a bill. Light is a phase on the links that matter hops. This module puts it on these twelve. A place has six links, one for each root and its opposite. The least loops are triangles.

**1. Which waves of light are there at rest?** Take a phase on each root that is the same at each place (`Flat`: no triangle has a flux).
* `flat_iff`: it is flat exactly if it is a slope in the three directions of space. So of six numbers three cost nothing and three do.
* The three that cost nothing are the start of three waves. One of them is a change of frame. **So there are two waves of light that go to rest at long waves, and three that do not.** By number the two have the same speed in each direction (`tools/silent_light.py`).

**2. The shortest wave** (`corner`, `corner_light`). At the momentum `π` along two axes:
* matter has no term of motion there, and the even term adds `16` units;
* the triangles give the field `cornerField` the cost `4` for each unit, and this field is no change of frame.
`corner_breaks`: so one wave of light there has enough for a pair, one at rest and one at the corner, if `2 m + 16 w ≤ 16 a`. Here `m` is the mass, `w` the even term, and `a` the speed of light over the speed of matter.

**By number** (`tools/silent_light.py`), with turn and move as one act and the links in the same pulse:
* **Two waves of light go over to a pair.** At long waves the amplitude is that of smooth space, to `0.4 %` for waves of some hundred hops. A change of frame does nothing.
* **With the link of `E8Action.LocalUnitary` the even term is as large as the odd one** (`w = 1`). Then the short waves of matter are lifted, and light as fast as matter never has enough for a pair with one wave, for the masses that were tried. But a charge above some speed gives off light until it is slower: from a momentum (as a rate) of `9 m` for `m = 0.05`, and of `2.5 m` for `m = 0.5`.
* With a smaller even term, near `0.7`, each charge holds itself, and short waves of light break up.
* **No price and no even term that were tried hold both**, for light matter. `RootHop.even_forced` gives `w = 1`, if a root that moves is still a reflection. It does not touch a vacuum: the bill is kept.

**The law for the price is new.** In one pulse light does not run away at any price, so its shortest wave sets no bound. The two tests that are left act from two sides. Slower light: fast charges give it off. Faster light: one wave of it has enough for a pair, since `(a² − 1)` times the square of its momentum passes `4 m²`, and at the corner from `a = w + m / 8` on (`corner_breaks`). **So for light matter the two speeds have to be the same**, up to a part of the order of `m`.

**Premises.** Matter takes the silent hops (`ClockStep`). Links and matter act in one pulse. The price is on triangles.
-/

noncomputable section
namespace E8Transitions.SilentLight
open E8Action.ClockAlignment

/-- The axes of a silent root: in units of a hop, with the signs. -/
def step (r : E8Action.ClockRing.V) (i : Fin 3) : ℤ := Space.place r i / 2

/-- The six links of a place. -/
def six : Fin 6 → Fin 3 → ℤ := ![![0, 1, 1], ![1, 0, 1], ![1, 1, 0], ![0, 1, -1], ![1, 0, -1], ![1, -1, 0]]

/-- **They are the twelve silent roots, up to the way.** -/
theorem six_are : (∀ r ∈ sliceRoots, ∃ a, step r = six a ∨ step r = -six a) ∧ ∀ a, ∃ r ∈ sliceRoots, step r = six a ∧ step (-r) = -six a := by decide +kernel

/-- The four triangles at a place, up to shifts and the way round, and which links they take: `a = b + c`. -/
def triangle : Fin 4 → Fin 6 × Fin 6 × Fin 6 := ![(1, 0, 5), (2, 0, 4), (2, 1, 3), (4, 5, 3)]

/-- Each is a triangle, and there is no other. -/
theorem triangles : (∀ t, six (triangle t).1 = six (triangle t).2.1 + six (triangle t).2.2) ∧
    ∀ a b c, six a = six b + six c → ∃ t, triangle t = (a, b, c) ∨ triangle t = (a, c, b) := by decide +kernel

/-- No triangle has a flux. -/
def Flat (f : Fin 6 → ℝ) : Prop := ∀ t, f (triangle t).1 = f (triangle t).2.1 + f (triangle t).2.2

/-- **Flat is the same as a slope.** So three of six directions cost nothing. -/
theorem flat_iff (f : Fin 6 → ℝ) : Flat f ↔ ∃! c : Fin 3 → ℝ, ∀ a, f a = ∑ i, c i * six a i := by
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [triangle, Matrix.cons_val] at h0 h1 h2 h3
    refine ⟨![(f 2 + f 5) / 2, (f 2 - f 5) / 2, (f 0 - f 3) / 2], fun a => ?_, fun c hc => ?_⟩
    · fin_cases a <;> simp [six, Fin.sum_univ_three] <;> linarith
    · have c0 := hc 0; have c2 := hc 2; have c3 := hc 3; have c5 := hc 5
      simp [six, Fin.sum_univ_three] at c0 c2 c3 c5
      funext i; fin_cases i <;> simp <;> linarith
  · rintro ⟨c, hc, _⟩ t
    simp only [hc]
    fin_cases t <;> simp [triangle, six, Fin.sum_univ_three] <;> ring

/-! ## The shortest wave -/

/-- The momentum `π` along the second and the third axis. -/
def cornerPhase (a : Fin 6) : ℤ := six a 1 + six a 2

/-- **At the corner matter has no term of motion, and the even term adds 16.** The phase of a hop is `π` times `cornerPhase`. -/
theorem corner : (∀ a, Real.sin (Real.pi * cornerPhase a) = 0) ∧ ∑ a, 2 * (1 - Real.cos (Real.pi * cornerPhase a)) = 16 := by
  constructor
  · intro a; rw [mul_comm]; exact Real.sin_int_mul_pi _
  · have c (n : ℤ) : Real.cos (Real.pi * n) = (-1) ^ n.natAbs := by
      rw [mul_comm, Real.cos_int_mul_pi]
      rcases Int.even_or_odd n with e | o
      · rw [e.neg_one_zpow, (Int.natAbs_even.2 e).neg_one_pow]
      · rw [o.neg_one_zpow, (Int.natAbs_odd.2 o).neg_one_pow]
    simp only [c]
    simp [Fin.sum_univ_succ, cornerPhase, six]
    norm_num

/-- What a wave at the corner is multiplied by along the link `a`: `1` or `−1`. -/
def cornerSign (a : Fin 6) : ℤ := if cornerPhase a % 2 = 0 then 1 else -1

/-- The flux of a field on the links at the corner: through the triangles `0, b, b + c` and `0, c, b + c`. -/
def cornerFlux (f : Fin 6 → ℤ) (t : Fin 4 × Bool) : ℤ :=
  let (a, b, c) := triangle t.1
  if t.2 then f b + cornerSign b * f c - f a else f c + cornerSign c * f b - f a

/-- What the link `a` gets from the triangles that it is in: the flux of `f` through each, times what a unit on `a` alone puts through it.
So `cornerCost f = r • f` says that the field `f` is a wave of its own, and `r` is the square of its rate, up to the two prices of a link. -/
def cornerCost (f : Fin 6 → ℤ) (a : Fin 6) : ℤ := ∑ t, cornerFlux (Pi.single a 1) t * cornerFlux f t

/-- A wave of light at the corner: `1` on the link `(1, 0, 1)` and `−1` on `(1, 0, −1)`. -/
def cornerField : Fin 6 → ℤ := ![0, 1, 0, 0, -1, 0]

/-- **The field costs `4` for each unit.** A change of frame (`cornerSign − 1`) costs nothing, and the field is at a right angle to it, so it is light and no change of names. -/
theorem corner_light :
    cornerCost cornerField = 4 • cornerField ∧ cornerField ≠ 0 ∧
      cornerCost (fun a => cornerSign a - 1) = 0 ∧ ∑ a, cornerField a * (cornerSign a - 1) = 0 := by decide +kernel

/-- **One wave of light at the corner has enough for a pair**: `m` at rest and `m + 16 w` at the corner. The rates are in units of the price of a hop, and light at the corner has the rate `16 a`. -/
theorem corner_breaks {m w a : ℝ} (h : 2 * m + 16 * w ≤ 16 * a) : m + (m + w * ∑ b, 2 * (1 - Real.cos (Real.pi * cornerPhase b))) ≤ 16 * a := by
  rw [corner.2]; linarith

end E8Transitions.SilentLight
