import E8Action.TimeSign
import E8Action.D4Gauge

/-!
# The triangle action is not a rule that moves the field

The field is a phase on each link of the D₄ lattice. Its distinctions are the phases around the triangles (`D4Gauge.tri`, `FlatPersistence`). The action weighs them all
alike. One axis of the lattice is time. Can the action, with another sign for time, be read as the rule that moves the links from one tick to the next?

* `two_clock_links`: a triangle has no link in time or two of them. So a sign or a weight for time has one number to choose: the weight `w` of the
  triangles with two clock links against the others, with the other sign. `Rule w` is then the field equation at each link.
* `clock_split`: a triangle with clock links reads the electric part and also the magnetic part. Together they read `96 E² + 48 B²`, and the others `48 B²`.
  So the sign cannot go to the electric part alone.
* `speedSq`: for long waves the square of the speed is `(1 − w)/(2w)`. `equal_weight_stops`: with equal weight, `w = 1`, it is zero. Then no wave travels.
  `unit_speed_iff`: the speed one needs `w = 1/3`. Nothing here gives this weight.
* `runs_away`: for each `w` between `0` and `1` there is a field that obeys the rule and grows without bound at a triangle.
* `no_weight`: so no weight gives a rule under which every wave travels and every field stays bounded.

`TimeSign` has the sign of time for the equation of the continuum, where the two parts are apart. This module shows that on the lattice the sign is not that of the triangles.
-/

noncomputable section
open Filter
namespace E8Action.TriangleTime

abbrev Site := Fin 4 → ℤ

/-- The 24 roots. The first coordinate is time. -/
def links : List Site := [![1, 1, 0, 0], ![1, -1, 0, 0], ![-1, 1, 0, 0], ![-1, -1, 0, 0], ![1, 0, 1, 0], ![1, 0, -1, 0], ![-1, 0, 1, 0], ![-1, 0, -1, 0], ![1, 0, 0, 1], ![1, 0, 0, -1], ![-1, 0, 0, 1], ![-1, 0, 0, -1], ![0, 1, 1, 0], ![0, 1, -1, 0], ![0, -1, 1, 0], ![0, -1, -1, 0], ![0, 1, 0, 1], ![0, 1, 0, -1], ![0, -1, 0, 1], ![0, -1, 0, -1], ![0, 0, 1, 1], ![0, 0, 1, -1], ![0, 0, -1, 1], ![0, 0, -1, -1]]

def dot (a b : Site) : ℤ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3

theorem links_are_roots : D4Gauge.roots.image D4Gauge.vec = links.toFinset ∧ links.length = 24 := by decide +kernel

/-- The links that make a triangle with `r` from one site. -/
def near (r : Site) : List Site := links.filter fun b => dot r b = 1

/-- No link of the triangle `0, a, b` is a step in time. -/
def Still (a b : Site) : Prop := a 0 = 0 ∧ b 0 = 0

instance (a b : Site) : Decidable (Still a b) := inferInstanceAs (Decidable (_ ∧ _))

/-- **None or two.** -/
theorem two_clock_links : ∀ a ∈ links, ∀ b ∈ near a, b - a ∈ links ∧
    (([a, b, b - a].filter fun r => r 0 ≠ 0).length = if Still a b then 0 else 2) := by decide +kernel

/-! ## What the triangles read -/

/-- The phase around the triangle `0, a, b` in a field with the electric part `E` and the magnetic part `B`, twice. -/
def reads (E B : Fin 3 → ℝ) (a b : Site) : ℝ :=
  E 0 * (a 0 * b 1 - b 0 * a 1) + E 1 * (a 0 * b 2 - b 0 * a 2) + E 2 * (a 0 * b 3 - b 0 * a 3) +
    B 0 * (a 2 * b 3 - a 3 * b 2) + B 1 * (a 3 * b 1 - a 1 * b 3) + B 2 * (a 1 * b 2 - a 2 * b 1)

/-- **The clock triangles read both parts.** -/
theorem clock_split (E B : Fin 3 → ℝ) :
    (links.map fun a => ((near a).map fun b => if Still a b then 0 else reads E B a b ^ 2).sum).sum =
        96 * (E 0 ^ 2 + E 1 ^ 2 + E 2 ^ 2) + 48 * (B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2) ∧
      (links.map fun a => ((near a).map fun b => if Still a b then reads E B a b ^ 2 else 0).sum).sum =
        48 * (B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2) := by
  constructor
  all_goals
    simp [links, near, dot, Still, reads, List.filter_cons]
    ring

/-- With the weight `-w` for the clock triangles the action reads `-96 w E² + 48 (1 - w) B²`. The ratio is the square of the speed. -/
def speedSq (w : ℝ) : ℝ := 48 * (1 - w) / (96 * w)

theorem equal_weight_stops : speedSq 1 = 0 := by simp [speedSq]

theorem unit_speed_iff {w : ℝ} (hw : 0 < w) : speedSq w = 1 ↔ w = 1 / 3 := by
  unfold speedSq; rw [div_eq_one_iff_eq (by positivity)]; constructor <;> intro h <;> linarith

/-- **Long waves stay bounded only for `w < 1`** (`TimeSign.bounded_iff`, where the equation is `s A'' = k² A` with `s` one over minus the square of the speed). -/
theorem long_waves {w k : ℝ} (hw : 0 < w) (h1 : w ≠ 1) (hk : k ≠ 0) :
    (∀ A A₁ A₂ : ℝ → ℝ, (∀ t, HasDerivAt A (A₁ t) t) → (∀ t, HasDerivAt A₁ (A₂ t) t) →
      TimeSign.Mode (-(1 / speedSq w)) k A A₂ → ∃ M, ∀ t, 0 ≤ t → |A t| ≤ M) ↔ w < 1 := by
  have n : 1 - w ≠ 0 := sub_ne_zero.2 h1.symm
  have s0 : speedSq w ≠ 0 := by unfold speedSq; positivity
  rw [TimeSign.bounded_iff (neg_ne_zero.2 (one_div_ne_zero s0)) hk, neg_lt_zero, one_div_pos]
  unfold speedSq
  constructor
  · intro h
    have := (div_pos_iff_of_pos_right (by positivity : 0 < 96 * w)).1 h
    linarith
  · intro h
    have : 0 < 1 - w := by linarith
    positivity

/-! ## The rule at each link -/

/-- The phase around the triangle `x, x + a, x + b`. -/
def around (θ : Site → Site → ℝ) (x a b : Site) : ℝ := θ x a + θ (x + a) (b - a) - θ x b

/-- The field equation of the triangle action, with the weight `-w` for the clock triangles. A link read backward has the opposite phase. -/
def Rule (w : ℝ) (θ : Site → Site → ℝ) : Prop :=
  (∀ x, ∀ r ∈ links, θ (x + r) (-r) = -θ x r) ∧
    ∀ x, ∀ r ∈ links, ((near r).map fun b => (if Still r b then 1 else -w) * around θ x r b).sum = 0

/-- The shape of the field that runs away. -/
def shape (z : ℝ) (r : Site) : ℝ :=
  if r 1 = 0 then (r 2 + r 3) * (if r 0 = 1 then z + 1 else if r 0 = 0 then 4 else (z + 1) / z) else 0

/-- It changes sign from site to site along one axis, and by the factor `z` at each tick. -/
def field (z : ℝ) (x r : Site) : ℝ := (-1) ^ x 1 * z ^ x 0 * shape z r

theorem field_shift {z : ℝ} (hz : z ≠ 0) (x s r : Site) : field z (x + s) r = (-1) ^ x 1 * z ^ x 0 * ((-1) ^ s 1 * z ^ s 0 * shape z r) := by
  unfold field
  rw [Pi.add_apply, Pi.add_apply, zpow_add₀ (by norm_num), zpow_add₀ hz]; ring

theorem shape_rule {z w : ℝ} (hz : z < 0) (h : w * (z ^ 2 - 6 * z + 1) = -8 * z) : ∀ r ∈ links,
    ((near r).map fun b => (if Still r b then 1 else -w) * (shape z r + (-1) ^ r 1 * z ^ r 0 * shape z (b - r) - shape z b)).sum = 0 := by
  have z0 : z ≠ 0 := hz.ne
  simp only [links, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show near ![1, 1, 0, 0] = [![1, 0, 1, 0], ![1, 0, -1, 0], ![1, 0, 0, 1], ![1, 0, 0, -1], ![0, 1, 1, 0], ![0, 1, -1, 0], ![0, 1, 0, 1], ![0, 1, 0, -1]] by decide +kernel]
    simp [Still, shape]
    try field_simp
    try linear_combination (8 * (0)) * h
  · rw [show near ![1, -1, 0, 0] = [![1, 0, 1, 0], ![1, 0, -1, 0], ![1, 0, 0, 1], ![1, 0, 0, -1], ![0, -1, 1, 0], ![0, -1, -1, 0], ![0, -1, 0, 1], ![0, -1, 0, -1]] by decide +kernel]
    simp [Still, shape]
    try field_simp
    try linear_combination (8 * (0)) * h
  · rw [show near ![-1, 1, 0, 0] = [![-1, 0, 1, 0], ![-1, 0, -1, 0], ![-1, 0, 0, 1], ![-1, 0, 0, -1], ![0, 1, 1, 0], ![0, 1, -1, 0], ![0, 1, 0, 1], ![0, 1, 0, -1]] by decide +kernel]
    simp [Still, shape]
    try field_simp
    try linear_combination (8 * (0)) * h
  · rw [show near ![-1, -1, 0, 0] = [![-1, 0, 1, 0], ![-1, 0, -1, 0], ![-1, 0, 0, 1], ![-1, 0, 0, -1], ![0, -1, 1, 0], ![0, -1, -1, 0], ![0, -1, 0, 1], ![0, -1, 0, -1]] by decide +kernel]
    simp [Still, shape]
    try field_simp
    try linear_combination (8 * (0)) * h
  · rw [show near ![1, 0, 1, 0] = [![1, 1, 0, 0], ![1, -1, 0, 0], ![1, 0, 0, 1], ![1, 0, 0, -1], ![0, 1, 1, 0], ![0, -1, 1, 0], ![0, 0, 1, 1], ![0, 0, 1, -1]] by decide +kernel]
    simp [Still, shape]
    try field_simp
    try linear_combination (8 * (0)) * h
  · rw [show near ![1, 0, -1, 0] = [![1, 1, 0, 0], ![1, -1, 0, 0], ![1, 0, 0, 1], ![1, 0, 0, -1], ![0, 1, -1, 0], ![0, -1, -1, 0], ![0, 0, -1, 1], ![0, 0, -1, -1]] by decide +kernel]
    simp [Still, shape]
    try field_simp
    try linear_combination (8 * (0)) * h
  · rw [show near ![-1, 0, 1, 0] = [![-1, 1, 0, 0], ![-1, -1, 0, 0], ![-1, 0, 0, 1], ![-1, 0, 0, -1], ![0, 1, 1, 0], ![0, -1, 1, 0], ![0, 0, 1, 1], ![0, 0, 1, -1]] by decide +kernel]
    simp [Still, shape]
    try field_simp
    try linear_combination (8 * (0)) * h
  · rw [show near ![-1, 0, -1, 0] = [![-1, 1, 0, 0], ![-1, -1, 0, 0], ![-1, 0, 0, 1], ![-1, 0, 0, -1], ![0, 1, -1, 0], ![0, -1, -1, 0], ![0, 0, -1, 1], ![0, 0, -1, -1]] by decide +kernel]
    simp [Still, shape]
    try field_simp
    try linear_combination (8 * (0)) * h
  · rw [show near ![1, 0, 0, 1] = [![1, 1, 0, 0], ![1, -1, 0, 0], ![1, 0, 1, 0], ![1, 0, -1, 0], ![0, 1, 0, 1], ![0, -1, 0, 1], ![0, 0, 1, 1], ![0, 0, -1, 1]] by decide +kernel]
    simp [Still, shape]
    try field_simp
    try linear_combination (8 * (0)) * h
  · rw [show near ![1, 0, 0, -1] = [![1, 1, 0, 0], ![1, -1, 0, 0], ![1, 0, 1, 0], ![1, 0, -1, 0], ![0, 1, 0, -1], ![0, -1, 0, -1], ![0, 0, 1, -1], ![0, 0, -1, -1]] by decide +kernel]
    simp [Still, shape]
    try field_simp
    try linear_combination (8 * (0)) * h
  · rw [show near ![-1, 0, 0, 1] = [![-1, 1, 0, 0], ![-1, -1, 0, 0], ![-1, 0, 1, 0], ![-1, 0, -1, 0], ![0, 1, 0, 1], ![0, -1, 0, 1], ![0, 0, 1, 1], ![0, 0, -1, 1]] by decide +kernel]
    simp [Still, shape]
    try field_simp
    try linear_combination (8 * (0)) * h
  · rw [show near ![-1, 0, 0, -1] = [![-1, 1, 0, 0], ![-1, -1, 0, 0], ![-1, 0, 1, 0], ![-1, 0, -1, 0], ![0, 1, 0, -1], ![0, -1, 0, -1], ![0, 0, 1, -1], ![0, 0, -1, -1]] by decide +kernel]
    simp [Still, shape]
    try field_simp
    try linear_combination (8 * (0)) * h
  · rw [show near ![0, 1, 1, 0] = [![1, 1, 0, 0], ![-1, 1, 0, 0], ![1, 0, 1, 0], ![-1, 0, 1, 0], ![0, 1, 0, 1], ![0, 1, 0, -1], ![0, 0, 1, 1], ![0, 0, 1, -1]] by decide +kernel]
    simp [Still, shape]
    try field_simp
    try linear_combination (8 * (0)) * h
  · rw [show near ![0, 1, -1, 0] = [![1, 1, 0, 0], ![-1, 1, 0, 0], ![1, 0, -1, 0], ![-1, 0, -1, 0], ![0, 1, 0, 1], ![0, 1, 0, -1], ![0, 0, -1, 1], ![0, 0, -1, -1]] by decide +kernel]
    simp [Still, shape]
    try field_simp
    try linear_combination (8 * (0)) * h
  · rw [show near ![0, -1, 1, 0] = [![1, -1, 0, 0], ![-1, -1, 0, 0], ![1, 0, 1, 0], ![-1, 0, 1, 0], ![0, -1, 0, 1], ![0, -1, 0, -1], ![0, 0, 1, 1], ![0, 0, 1, -1]] by decide +kernel]
    simp [Still, shape]
    try field_simp
    try linear_combination (8 * (0)) * h
  · rw [show near ![0, -1, -1, 0] = [![1, -1, 0, 0], ![-1, -1, 0, 0], ![1, 0, -1, 0], ![-1, 0, -1, 0], ![0, -1, 0, 1], ![0, -1, 0, -1], ![0, 0, -1, 1], ![0, 0, -1, -1]] by decide +kernel]
    simp [Still, shape]
    try field_simp
    try linear_combination (8 * (0)) * h
  · rw [show near ![0, 1, 0, 1] = [![1, 1, 0, 0], ![-1, 1, 0, 0], ![1, 0, 0, 1], ![-1, 0, 0, 1], ![0, 1, 1, 0], ![0, 1, -1, 0], ![0, 0, 1, 1], ![0, 0, -1, 1]] by decide +kernel]
    simp [Still, shape]
    try field_simp
    try linear_combination (8 * (0)) * h
  · rw [show near ![0, 1, 0, -1] = [![1, 1, 0, 0], ![-1, 1, 0, 0], ![1, 0, 0, -1], ![-1, 0, 0, -1], ![0, 1, 1, 0], ![0, 1, -1, 0], ![0, 0, 1, -1], ![0, 0, -1, -1]] by decide +kernel]
    simp [Still, shape]
    try field_simp
    try linear_combination (8 * (0)) * h
  · rw [show near ![0, -1, 0, 1] = [![1, -1, 0, 0], ![-1, -1, 0, 0], ![1, 0, 0, 1], ![-1, 0, 0, 1], ![0, -1, 1, 0], ![0, -1, -1, 0], ![0, 0, 1, 1], ![0, 0, -1, 1]] by decide +kernel]
    simp [Still, shape]
    try field_simp
    try linear_combination (8 * (0)) * h
  · rw [show near ![0, -1, 0, -1] = [![1, -1, 0, 0], ![-1, -1, 0, 0], ![1, 0, 0, -1], ![-1, 0, 0, -1], ![0, -1, 1, 0], ![0, -1, -1, 0], ![0, 0, 1, -1], ![0, 0, -1, -1]] by decide +kernel]
    simp [Still, shape]
    try field_simp
    try linear_combination (8 * (0)) * h
  · rw [show near ![0, 0, 1, 1] = [![1, 0, 1, 0], ![-1, 0, 1, 0], ![1, 0, 0, 1], ![-1, 0, 0, 1], ![0, 1, 1, 0], ![0, -1, 1, 0], ![0, 1, 0, 1], ![0, -1, 0, 1]] by decide +kernel]
    simp [Still, shape]
    try field_simp
    linear_combination 4 * h
  · rw [show near ![0, 0, 1, -1] = [![1, 0, 1, 0], ![-1, 0, 1, 0], ![1, 0, 0, -1], ![-1, 0, 0, -1], ![0, 1, 1, 0], ![0, -1, 1, 0], ![0, 1, 0, -1], ![0, -1, 0, -1]] by decide +kernel]
    simp [Still, shape]
    try field_simp
    try linear_combination (8 * (0)) * h
  · rw [show near ![0, 0, -1, 1] = [![1, 0, -1, 0], ![-1, 0, -1, 0], ![1, 0, 0, 1], ![-1, 0, 0, 1], ![0, 1, -1, 0], ![0, -1, -1, 0], ![0, 1, 0, 1], ![0, -1, 0, 1]] by decide +kernel]
    simp [Still, shape]
    try field_simp
    try linear_combination (8 * (0)) * h
  · rw [show near ![0, 0, -1, -1] = [![1, 0, -1, 0], ![-1, 0, -1, 0], ![1, 0, 0, -1], ![-1, 0, 0, -1], ![0, 1, -1, 0], ![0, -1, -1, 0], ![0, 1, 0, -1], ![0, -1, 0, -1]] by decide +kernel]
    simp [Still, shape]
    try field_simp
    linear_combination (-4) * h

theorem field_rule {z w : ℝ} (hz : z < 0) (h : w * (z ^ 2 - 6 * z + 1) = -8 * z) : Rule w (field z) := by
  have z0 : z ≠ 0 := hz.ne
  constructor
  · intro x r hr
    rw [field_shift z0]
    unfold field
    rw [← mul_neg]
    congr 1
    revert r
    simp only [links, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      simp [shape]
      try field_simp
      try ring
  · intro x r hr
    have e (b : Site) : (if Still r b then 1 else -w) * around (field z) x r b =
        (-1) ^ x 1 * z ^ x 0 * ((if Still r b then 1 else -w) * (shape z r + (-1) ^ r 1 * z ^ r 0 * shape z (b - r) - shape z b)) := by
      unfold around; rw [field_shift z0]; unfold field; ring
    simp only [e, List.sum_map_mul_left]
    refine mul_eq_zero_of_right _ ?_
    exact shape_rule hz h r hr

/-- **For each weight below one a field runs away.** -/
theorem runs_away {w : ℝ} (h0 : 0 < w) (h1 : w < 1) : ∃ θ, Rule w θ ∧ ∃ a ∈ links, ∃ b ∈ near a,
    ∀ M : ℝ, ∃ n : ℕ, M < |around θ ![2 * n, 0, 0, 0] a b| := by
  set s := 8 / w - 6 with hs
  have s2 : 2 < s := by
    have : 8 < 8 / w := by rw [lt_div_iff₀ h0]; linarith
    linarith
  set q := √(s ^ 2 - 4)
  have q0 : 0 < q := Real.sqrt_pos.2 (by nlinarith)
  have qq : q ^ 2 = s ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  set z := (-s - q) / 2 with hz
  have z1 : z < -1 := by rw [hz]; linarith
  have rel : z ^ 2 + s * z + 1 = 0 := by rw [hz]; linear_combination qq / 4
  refine ⟨field z, field_rule (by linarith) ?_, ![1, 0, 1, 0], by decide +kernel, ![0, 0, 1, 1], by decide +kernel, fun M => ?_⟩
  · have : w * s = 8 - 6 * w := by rw [hs]; field_simp
    linear_combination w * rel - z * this
  · have f (n : ℕ) : around (field z) ![2 * n, 0, 0, 0] ![1, 0, 1, 0] ![0, 0, 1, 1] = (z ^ 2) ^ n * (2 * (z + 1) - 8) := by
      have z0 : z ≠ 0 := by linarith
      unfold around
      rw [field_shift z0]
      unfold field
      simp [shape]
      rw [show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, pow_mul]
      field_simp
      ring
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M (show 1 < z ^ 2 by nlinarith)
    refine ⟨n, hn.trans_le ?_⟩
    rw [f, abs_mul, abs_of_pos (pow_pos (by nlinarith) n)]
    refine le_mul_of_one_le_right (by positivity) ?_
    rw [abs_of_neg (by linarith)]; linarith

/-- **No weight serves.** Below one a field runs away. From one on, no long wave travels. -/
theorem no_weight {w : ℝ} (hw : 0 < w) : (∃ θ, Rule w θ ∧ ∃ a ∈ links, ∃ b ∈ near a, ∀ M : ℝ, ∃ n : ℕ, M < |around θ ![2 * n, 0, 0, 0] a b|) ∨
    speedSq w ≤ 0 := by
  rcases lt_or_ge w 1 with h | h
  · exact Or.inl (runs_away hw h)
  · exact Or.inr (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

end E8Action.TriangleTime
