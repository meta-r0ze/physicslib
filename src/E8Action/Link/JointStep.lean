import E8Action.Link.ShortestWave

/-!
# Can charged matter and its links move together?

`ShortestWave.crossing`: the parts of `ForwardStep.walk` for two axes are not orthogonal. They cancel only between the two ways around a square. This module asks what a step of matter with links must be.

**1. The walk fails** (`walk_loses`). On a closed lattice put the phase `−1` on one link. A carrier that is at two places, each with the weight `1/2`, has the norm `1` before the step and `(21 + √3)/18 ≈ 1.26` after it. The loss or gain reads only the phase around the square (`flux_frame`), and a step with other frames is the same step (`covariant`).

**2. What is forced** (`forced`, `all_orthogonal`). Let a step of the six hops keep the norm with no phases, and also with one square on each pair of axes that has a phase. Then **the parts of any two directions have orthogonal ranges**. One square with a phase serves the four directions of its two axes (`other_corner`). Two opposite hops are orthogonal with no phase at all (`opposite`). No other phases are needed.
* `coin_and_shift`: such a step is a unitary on the node, then a hop that reads the direction from a part of the node, `A d = P d · W`. `coin_keeps`: and each such step keeps the norm for all phases.
* `enough_room`: six directions need six dimensions. **`Spin` has four.** `sixfold`: if a symmetry takes each direction to each other, the number of dimensions is a multiple of six. **The two walls have eight.** The parts of the walk have the rank two (`tools/joint_step.py`), and six of these need twelve.
* `no_copy`: a register that has the walk in it as a fixed part (`A d J = J w d`) does not exist.

**3. A record on the link does not mend it** (`record_breaks`). Let each hop write its unit on its link. There are two places and two states of the links, with one law of Gauss (`record_law`), for which one way around the square ends in one and the same state, and the other way does not. So nothing cancels, and the norm changes by the same number. Different records help only if the two ways never end alike.

**4. A joint step exists** (`joint`). Give the node one more thing to hold: **the direction**, six values. In one tick a unitary acts on it at the place, and then the carrier hops that way, writes one unit on the link, and holds the way back.
* `swap_swap`: hop and record together are an exchange of states that is its own inverse. `joint_norm`, `joint_back`: the step keeps the norm of matter and links together, for each such unitary, and it can be undone. `joint_gauss`: Gauss holds exactly. One hop by construction.
* `six_runs`, `joint_runs`: such steps exist, and a charge at rest next to its opposite moves to the six next places and leaves one unit behind it.
* `grover_square`, `grover_symmetric`: the unitary that treats all six directions alike.

**5. The free waves survive as a sector** (`carries`). With this unitary there is a map `J(k)` of a few hops from the old register with `U(k) J(k) = J(k) w(k)`, for the massless walk and for the one with mass (here with one more side of two values, which is not needed: `PortCoin.carries_mass_slim`). So the waves have **the same phase at each momentum**: `cos ω = cos μ · mean k`. `J` has no zero if the mass is not zero. It is not a fixed map, as `no_copy` says. So the spectrum survives and the operator does not.
* `sector_first`, `sector_second`: with phases on the links that do not change, the sector is kept exactly.
* **`kick_leaves`: a change of the phases takes the carrier out of the sector.** Light changes the phases in each tick. The other waves of the register have the phases `0` and `π` at every momentum, so they do not move (`idle`). A slow charge with a small mass is near them in phase.

* **The spin only looks on.** The unitary and the hop act on the direction and the side, and as `1` on `Spin`. The spin comes in by the map `J` alone. So this step has the waves of the walk and not a coupling of spin and field.

**6. It is not the only one.** `three_ways`: three unitaries that treat all axes alike and keep norm and Gauss, for a carrier that stays between two places, one that goes straight on, and one that has the cone. `dressed_keeps`: a step may be followed by any phase at the place that reads the squares and is `1` where they have none. This changes nothing without a field. `axis_keeps`: on `Spin` itself a step with **one axis for each tick** keeps the norm for all phases, by `(1 ± αⱼ)/2`. It has another cone and it reads the tick (`tools/joint_step.py`).

**What is not derived.**
* That a node holds the direction. `PortRegister` shows that a charge that writes on its links must hold it, and that no reading of the links replaces it. Not derived is where E8 keeps it. `Spin` has four dimensions and the two walls eight, and `E8Constants.CarrierDirectionRegister` has the five directions of a composite, three lines of space and two of time. The six values have a name in E8: they are the six forward roots (`ParticleSubstrate.ForwardTicks.six_ticks`), one for each way. So the register would say which root fired last. That a carrier keeps this is a new premise. A hop that is steered by a part of the node is a premise in the repo already (`E8Transfer.SelectiveCarrierRouting`), there for one axis.
* Which unitary acts at the node (`PortCoin` has all of them). Norm, Gauss, one hop, and the symmetry of the axes do not choose (`three_ways`). The free cone chooses `grover`, but the free cone comes from the walk that fails.
* So no result of the repo is replaced here. **The free walk is a law for matter with no field.** What a charge does while a field acts on it has no rule yet.

**Premises.** The six hops, one for each tick. That the parts of the step are the same at each place and do not read the field, but for the phase of the hop. A part that reads the numbers on the links is excluded for `Spin` too (`PortRegister.record_forces`). One that also changes the numbers of other links is not.
-/

noncomputable section
open Finset Matrix
open scoped Kronecker
open scoped ENNReal ComplexOrder
namespace E8Action.JointStep

/-! ## Steps with phases on the links -/

section general
variable {X D n : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D] [Fintype n] [DecidableEq n]
variable (e : D → X) (θ : D → X → ℂ) (A : D → Matrix n n ℂ)

/-- One tick. The part `A d` goes along `d` and gets the phase of its link. -/
def step (ψ : X → n → ℂ) : X → n → ℂ := fun y => ∑ d, θ d (y - e d) • (A d *ᵥ ψ (y - e d))

/-- The overlap of two states. -/
def overlap (φ ψ : X → n → ℂ) : ℂ := ∑ x, star (φ x) ⬝ᵥ ψ x

/-- The step keeps all overlaps, and so the norm. -/
def Keeps : Prop := ∀ φ ψ, overlap (step e θ A φ) (step e θ A ψ) = overlap φ ψ

/-- A carrier at one place. -/
def place (x : X) (v : n → ℂ) : X → n → ℂ := Pi.single x v

/-- What the step does to the overlap of two places. -/
def cross (x z : X) : Matrix n n ℂ := ∑ d, ∑ f, if x + e d = z + e f then (star (θ d x) * θ f z) • ((A d)ᴴ * A f) else 0

omit [Fintype X] [DecidableEq D] [DecidableEq n] in
theorem step_place (x : X) (v : n → ℂ) (y : X) : step e θ A (place x v) y = ∑ d, if x + e d = y then θ d x • (A d *ᵥ v) else 0 := by
  refine sum_congr rfl fun d _ => ?_
  by_cases h : x + e d = y
  · subst h; simp [place]
  · have : y - e d ≠ x := fun k => h (by rw [← k]; abel)
    simp [place, h, this]

omit [DecidableEq D] [DecidableEq n] in
theorem overlap_places (x z : X) (v w : n → ℂ) : overlap (step e θ A (place x v)) (step e θ A (place z w)) = star v ⬝ᵥ (cross e θ A x z *ᵥ w) := by
  have t (d f : D) : ∑ y, star (if x + e d = y then θ d x • (A d *ᵥ v) else 0) ⬝ᵥ (if z + e f = y then θ f z • (A f *ᵥ w) else 0)
      = star v ⬝ᵥ ((if x + e d = z + e f then (star (θ d x) * θ f z) • ((A d)ᴴ * A f) else 0) *ᵥ w) := by
    rw [sum_eq_single (x + e d) (fun y _ h => by simp [Ne.symm h]) (by simp)]
    by_cases h : x + e d = z + e f
    · simp only [h, ite_true, star_smul, smul_dotProduct, dotProduct_smul, smul_mulVec, ← mulVec_mulVec, star_mulVec, smul_eq_mul]
      rw [← dotProduct_mulVec]; ring
    · simp [h, Ne.symm h]
  simp only [overlap, step_place, star_sum, sum_dotProduct, dotProduct_sum]
  rw [sum_comm]
  simp only [cross, sum_mulVec, dotProduct_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun d _ => t d f

theorem ext_dot {M N : Matrix n n ℂ} (h : ∀ v w : n → ℂ, star v ⬝ᵥ (M *ᵥ w) = star v ⬝ᵥ (N *ᵥ w)) : M = N := by
  ext i j
  have := h (Pi.single i 1) (Pi.single j 1)
  simpa [← Pi.single_star] using this

omit [DecidableEq D] in
/-- **Norm in the picture of places.** -/
theorem cross_of_keeps (h : Keeps e θ A) (x z : X) : cross e θ A x z = if x = z then 1 else 0 := by
  refine ext_dot fun v w => ?_
  rw [← overlap_places, h]
  unfold overlap place
  by_cases k : x = z
  · subst k
    rw [sum_eq_single x (fun y _ g => by simp [g]) (by simp)]; simp
  · rw [sum_eq_single x (fun y _ g => by simp [g]) (by simp)]; simp [k]

omit [Fintype X] [DecidableEq X] [DecidableEq D] [DecidableEq n] in
/-- **Other frames, the same step.** -/
theorem covariant (χ : X → ℂ) (u : ∀ x, star (χ x) * χ x = 1) (ψ : X → n → ℂ) :
    step e (fun d x => χ (x + e d) * θ d x * star (χ x)) A (fun x => χ x • ψ x) = fun x => χ x • step e θ A ψ x := by
  funext y
  simp only [step, smul_sum, sub_add_cancel, mulVec_smul, smul_smul]
  refine sum_congr rfl fun d _ => ?_
  congr 1
  linear_combination (χ y * θ d (y - e d)) * u (y - e d)

/-! ### The other way round: a coin and a hop -/

omit [Fintype X] [DecidableEq X] [AddCommGroup X] [DecidableEq n] in
/-- **A step with orthogonal parts is a unitary on the node and then a hop that reads the direction.** -/
theorem coin_and_shift [DecidableEq n] (o : ∀ a b, a ≠ b → (A a)ᴴ * A b = 0) (s : ∑ d, (A d)ᴴ * A d = 1) :
    let W := ∑ d, A d
    Wᴴ * W = 1 ∧ (∀ d, A d = A d * Wᴴ * W) ∧ (∀ d, (A d * Wᴴ)ᴴ = A d * Wᴴ) ∧ (∀ a b, A a * Wᴴ * (A b * Wᴴ) = if a = b then A a * Wᴴ else 0) ∧ ∑ d, A d * Wᴴ = 1 := by
  intro W
  have u (d : D) : Wᴴ * A d = (A d)ᴴ * A d := by
    simp only [W, conjTranspose_sum, sum_mul]
    exact sum_eq_single d (fun b _ h => o b d h) (by simp)
  have un : Wᴴ * W = 1 := by rw [← s]; simp only [W, mul_sum]; exact sum_congr rfl fun d _ => u d
  have nu : W * Wᴴ = 1 := mul_eq_one_comm.1 un
  have one : ∑ d, A d * Wᴴ = 1 := by rw [← sum_mul]; exact nu
  have z (a b : D) (h : a ≠ b) : (A a * Wᴴ)ᴴ * (A b * Wᴴ) = 0 := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (A a)ᴴ, o a b h, Matrix.zero_mul, Matrix.mul_zero]
  have q (d : D) : A d * Wᴴ = (A d * Wᴴ)ᴴ * (A d * Wᴴ) := by
    have h1 : (∑ b, A b * Wᴴ)ᴴ * (A d * Wᴴ) = A d * Wᴴ := by rw [one, conjTranspose_one, Matrix.one_mul]
    rw [conjTranspose_sum, sum_mul, sum_eq_single d (fun b _ h => z b d h) (by simp)] at h1
    exact h1.symm
  have her (d : D) : (A d * Wᴴ)ᴴ = A d * Wᴴ := by
    rw [q d, conjTranspose_mul, conjTranspose_conjTranspose]
  refine ⟨un, fun d => by rw [Matrix.mul_assoc, un, Matrix.mul_one], her, fun a b => ?_, one⟩
  split_ifs with h
  · subst h; conv_rhs => rw [q a, her a]
  · rw [← her a, z a b h]

omit [DecidableEq X] [DecidableEq D] in
/-- **Each such step keeps the norm, for all phases.** -/
theorem coin_keeps (o : ∀ a b, a ≠ b → (A a)ᴴ * A b = 0) (s : ∑ d, (A d)ᴴ * A d = 1) (u : ∀ d x, star (θ d x) * θ d x = 1) : Keeps e θ A := by
  intro φ ψ
  have t (y : X) : star (step e θ A φ y) ⬝ᵥ step e θ A ψ y = ∑ d, star (φ (y - e d)) ⬝ᵥ (((A d)ᴴ * A d) *ᵥ ψ (y - e d)) := by
    simp only [step, star_sum, sum_dotProduct, dotProduct_sum]
    refine sum_congr rfl fun d _ => ?_
    have g (d f : D) : star (θ d (y - e d) • (A d *ᵥ φ (y - e d))) ⬝ᵥ (θ f (y - e f) • (A f *ᵥ ψ (y - e f))) = star (θ d (y - e d)) * θ f (y - e f) * (star (φ (y - e d)) ⬝ᵥ (((A d)ᴴ * A f) *ᵥ ψ (y - e f))) := by
      simp only [star_smul, smul_dotProduct, dotProduct_smul, ← mulVec_mulVec, star_mulVec, smul_eq_mul]
      rw [← dotProduct_mulVec]; ring
    rw [sum_eq_single d (fun f _ h => by rw [g, o f d h]; simp) (by simp), g, u, one_mul]
  simp only [overlap, t]
  rw [sum_comm]
  have c (d : D) : ∑ y, star (φ (y - e d)) ⬝ᵥ (((A d)ᴴ * A d) *ᵥ ψ (y - e d)) = ∑ y, star (φ y) ⬝ᵥ (((A d)ᴴ * A d) *ᵥ ψ y) := Equiv.sum_comp (Equiv.subRight (e d)) fun y => star (φ y) ⬝ᵥ (((A d)ᴴ * A d) *ᵥ ψ y)
  rw [sum_congr rfl fun d _ => c d, sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← dotProduct_sum, ← sum_mulVec, s, one_mulVec]

omit [DecidableEq X] [DecidableEq D] [DecidableEq n] in
/-- **A phase at the place that reads the field may follow.** So the step with a field is not fixed by the one without. -/
theorem dressed_keeps (h : Keeps e θ A) (V : X → ℂ) (u : ∀ x, star (V x) * V x = 1) (φ ψ : X → n → ℂ) :
    overlap (fun x => V x • step e θ A φ x) (fun x => V x • step e θ A ψ x) = overlap φ ψ := by
  rw [← h φ ψ]
  refine sum_congr rfl fun x _ => ?_
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, u, one_mul]

/-! ### Room -/

omit [Fintype X] [DecidableEq X] [AddCommGroup X] [DecidableEq D] [DecidableEq n] in
/-- **Each direction needs its own dimension.** -/
theorem enough_room [DecidableEq n] (o : ∀ a b, a ≠ b → (A a)ᴴ * A b = 0) (nz : ∀ d, A d ≠ 0) : Fintype.card D ≤ Fintype.card n := by
  have ex (d : D) : ∃ v, A d *ᵥ v ≠ 0 := by
    by_contra h; push Not at h
    exact nz d (ext_dot fun a b => by simp [h b])
  choose v hv using ex
  have li : LinearIndependent ℂ fun d => A d *ᵥ v d := by
    rw [Fintype.linearIndependent_iff]
    intro g hg d
    have := congrArg (fun x => star (A d *ᵥ v d) ⬝ᵥ x) hg
    simp only [dotProduct_sum, dotProduct_smul, dotProduct_zero] at this
    have z (f : D) (h : f ≠ d) : star (A d *ᵥ v d) ⬝ᵥ (A f *ᵥ v f) = 0 := by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, o d f (Ne.symm h)]; simp
    rw [sum_eq_single d (fun f _ h => by rw [z f h, smul_zero]) (by simp), smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_right fun k => hv d (dotProduct_star_self_eq_zero.1 k)
  have := li.fintype_card_le_finrank
  simpa using this

omit [Fintype X] [DecidableEq X] [AddCommGroup X] in
/-- **With parts of one size the number of directions divides the number of dimensions.** `like` holds if a symmetry takes each part to each other part. -/
theorem sixfold (o : ∀ a b, a ≠ b → (A a)ᴴ * A b = 0) (s : ∑ d, (A d)ᴴ * A d = 1) (like : ∀ a b, ((A a)ᴴ * A a).trace = ((A b)ᴴ * A b).trace) : Fintype.card D ∣ Fintype.card n := by
  classical
  rcases isEmpty_or_nonempty D with h | ⟨⟨a⟩⟩
  · have : (1 : Matrix n n ℂ) = 0 := by rw [← s]; simp
    have t := congrArg Matrix.trace this
    rw [Matrix.trace_one, Matrix.trace_zero] at t
    rw [Nat.cast_eq_zero.1 t]; exact dvd_zero _
  have idem : (A a)ᴴ * A a * ((A a)ᴴ * A a) = (A a)ᴴ * A a := by
    have e : (∑ d, (A a)ᴴ * A d) = (A a)ᴴ * A a := sum_eq_single a (fun b _ h => o a b (Ne.symm h)) (by simp)
    have e' : (∑ d, (A d)ᴴ * A a) = (A a)ᴴ * A a := sum_eq_single a (fun b _ h => o b a h) (by simp)
    obtain ⟨un, -, -, -, -⟩ := coin_and_shift A o s
    have nu := mul_eq_one_comm.1 un
    calc (A a)ᴴ * A a * ((A a)ᴴ * A a) = (∑ d, (A a)ᴴ * A d) * (∑ d, (A d)ᴴ * A a) := by rw [e, e']
      _ = (A a)ᴴ * ((∑ d, A d) * (∑ d, A d)ᴴ) * A a := by rw [← mul_sum, ← sum_mul, conjTranspose_sum]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [nu, Matrix.mul_one]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ((A a)ᴴ * A a).trace = m := by
    have i : IsIdempotentElem (toLin' ((A a)ᴴ * A a)) := by
      change toLin' _ * toLin' _ = _
      rw [Module.End.mul_eq_comp, ← toLin'_mul, idem]
    exact ⟨_, by rw [← Matrix.trace_toLin'_eq]; exact (LinearMap.IsIdempotentElem.isProj_range _ i).trace⟩
  have t := congrArg Matrix.trace s
  rw [Matrix.trace_sum, sum_congr rfl fun d _ => (like d a).trans hm, sum_const, card_univ, Matrix.trace_one, nsmul_eq_mul] at t
  exact ⟨m, by exact_mod_cast t.symm⟩

omit [Fintype D] [DecidableEq D] [DecidableEq n] in
/-- **No fixed copy.** If the parts `w` are not orthogonal, no register with orthogonal parts has them in a fixed place. -/
theorem no_copy {m : Type*} [Fintype m] [DecidableEq m] (w : D → Matrix m m ℂ) (J : Matrix n m ℂ) (iso : Jᴴ * J = 1) (copy : ∀ d, A d * J = J * w d) (o : ∀ a b, a ≠ b → (A a)ᴴ * A b = 0) (a b : D) (ab : a ≠ b) : (w a)ᴴ * w b = 0 := by
  calc (w a)ᴴ * w b = (w a)ᴴ * (Jᴴ * J) * w b := by rw [iso, Matrix.mul_one]
    _ = (A a * J)ᴴ * (A b * J) := by rw [copy, copy, conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = Jᴴ * ((A a)ᴴ * A b) * J := by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [o a b ab]; simp

end general

/-! ## The six directions -/

/-- An axis and a sense. -/
abbrev Way := Fin 3 × Bool

/-- The opposite one. -/
def flip (a : Way) : Way := (a.1, !a.2)

theorem flip_flip (a : Way) : flip (flip a) = a := by simp [flip]

section cubic
variable {X : Type*} [AddCommGroup X]

/-- The hop along `a`. -/
def hop (d : Fin 3 → X) (a : Way) : X := if a.2 then d a.1 else -d a.1

theorem hop_flip (d : Fin 3 → X) (a : Way) : hop d (flip a) = -hop d a := by unfold hop flip; cases a.2 <;> simp

/-- The lattice is wide enough: two hops, one there and one back, end at the same place as two others only the other way around the square. -/
def Wide (d : Fin 3 → X) : Prop := Function.Injective (hop d) ∧ ∀ a b, a ≠ b → ∀ c f, hop d c - hop d f = hop d a - hop d b → (c = a ∧ f = b) ∨ (c = flip b ∧ f = flip a)

/-- The closed lattice of the length `6`. -/
abbrev Six := Fin 3 → ZMod 6

def sixHop (j : Fin 3) : Six := Pi.single j 1

theorem six_wide : Wide sixHop := by
  constructor
  · intro a b; revert a b; decide +kernel
  · have h : ∀ a b c f : Way, a ≠ b → hop sixHop c - hop sixHop f = hop sixHop a - hop sixHop b → (c = a ∧ f = b) ∨ (c = flip b ∧ f = flip a) := by decide +kernel
    exact fun a b ab c f => h a b c f ab

variable [Fintype X] [DecidableEq X] {n : Type*} [Fintype n] [DecidableEq n]
variable {d : Fin 3 → X} (θ : Way → X → ℂ) (A : Way → Matrix n n ℂ)

/-- The phases of the first and of the second way around the square on `a` and `b`, from `x` to `x + a − b`. -/
def first (d : Fin 3 → X) (a b : Way) (x : X) : ℂ := star (θ a x) * θ b (x + hop d a - hop d b)
def second (d : Fin 3 → X) (a b : Way) (x : X) : ℂ := star (θ (flip b) x) * θ (flip a) (x + hop d a - hop d b)

omit [Fintype X] [DecidableEq X] in
/-- **Only the square is read.** A change of the frames changes both ways by the same phase. -/
theorem flux_frame (χ : X → ℂ) (u : ∀ x, star (χ x) * χ x = 1) (a b : Way) (x : X) :
    let θ' := fun c y => χ (y + hop d c) * θ c y * star (χ y)
    first θ' d a b x * star (second θ' d a b x) = first θ d a b x * star (second θ d a b x) := by
  intro θ'
  have p : x + hop d a - hop d b + hop d b = x + hop d a := by abel
  have q : x + hop d a - hop d b + hop d (flip a) = x + hop d (flip b) := by rw [hop_flip, hop_flip]; abel
  simp only [first, second, θ', p, q, star_mul', star_star]
  set z := x + hop d a - hop d b
  have u1 := u (x + hop d a)
  have u2 := u (x + hop d (flip b))
  have u3 := u x
  have u4 := u z
  calc _ = (star (θ a x) * θ b z * (θ (flip b) x * star (θ (flip a) z))) * (star (χ (x + hop d a)) * χ (x + hop d a)) * (star (χ (x + hop d (flip b))) * χ (x + hop d (flip b))) * (star (χ x) * χ x) * (star (χ z) * χ z) := by ring
    _ = _ := by rw [u1, u2, u3, u4]; ring

omit [Fintype X] [DecidableEq X] in
/-- **One square serves all four corners.** Read from the next corner, with the way `b` turned round, it has the conjugate phase. -/
theorem other_corner (link : ∀ a x, θ (flip a) (x + hop d a) = star (θ a x)) (a b : Way) (x : X) :
    first θ d a (flip b) (x - hop d b) * star (second θ d a (flip b) (x - hop d b)) = star (first θ d a b x * star (second θ d a b x)) := by
  have p : x - hop d b + hop d a - hop d (flip b) = x + hop d a := by rw [hop_flip]; abel
  have l1 := link b (x + hop d a - hop d b)
  rw [show x + hop d a - hop d b + hop d b = x + hop d a by abel] at l1
  have l2 := link a x
  have l3 := link b (x - hop d b)
  rw [sub_add_cancel] at l3
  have l4 := link a (x - hop d b)
  rw [show x - hop d b + hop d a = x + hop d a - hop d b by abel] at l4
  simp only [first, second, p, flip_flip, l1, l2, l3, l4, star_mul', star_star]
  ring

omit [Fintype X] [DecidableEq n] in
theorem cross_two (W : Wide d) {a b : Way} (ab : a.1 ≠ b.1) (x : X) :
    cross (hop d) θ A x (x + hop d a - hop d b) = first θ d a b x • ((A a)ᴴ * A b) + second θ d a b x • ((A (flip b))ᴴ * A (flip a)) := by
  have ne : a ≠ b := fun h => ab (by rw [h])
  have nf : a ≠ flip b := fun h => ab (by rw [h]; rfl)
  have k (c f : Way) : x + hop d c = x + hop d a - hop d b + hop d f ↔ (c = a ∧ f = b) ∨ (c = flip b ∧ f = flip a) := by
    constructor
    · intro h; exact W.2 a b ne c f (by have := congrArg (fun t => t - x - hop d f) h; rw [show x + hop d c - x - hop d f = hop d c - hop d f by abel] at this; rw [this]; abel)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · abel
      · rw [hop_flip, hop_flip]; abel
  have s (c f : Way) : (if x + hop d c = x + hop d a - hop d b + hop d f then (star (θ c x) * θ f (x + hop d a - hop d b)) • ((A c)ᴴ * A f) else 0)
      = (if c = a then if f = b then first θ d a b x • ((A a)ᴴ * A b) else 0 else 0) + if c = flip b then if f = flip a then second θ d a b x • ((A (flip b))ᴴ * A (flip a)) else 0 else 0 := by
    by_cases h1 : c = a
    · subst h1
      by_cases h2 : f = b
      · subst h2; simp [nf, first]
      · simp [k, h2, nf]
    · by_cases h3 : c = flip b
      · subst h3
        by_cases h4 : f = flip a
        · subst h4; simp [k, h1, second]
        · simp [k, h1, h4]
      · simp [k, h1, h3]
  simp only [cross, s, sum_add_distrib]
  simp

/-- **The parts are forced to be orthogonal** by one square that has a phase, together with the step that has none. -/
theorem forced (W : Wide d) (free : Keeps (hop d) (fun _ _ => 1) A) (keep : Keeps (hop d) θ A) {a b : Way} (ab : a.1 ≠ b.1) (x : X) (flux : first θ d a b x ≠ second θ d a b x) :
    (A a)ᴴ * A b = 0 ∧ (A (flip b))ᴴ * A (flip a) = 0 := by
  have ne : x ≠ x + hop d a - hop d b := by
    intro h
    have : hop d a = hop d b := by have := congrArg (fun t => t - x + hop d b) h; rw [show x - x + hop d b = hop d b by abel, show x + hop d a - hop d b - x + hop d b = hop d a by abel] at this; exact this.symm
    exact ab (by rw [W.1 this])
  have p := cross_of_keeps _ _ _ free x (x + hop d a - hop d b)
  have q := cross_of_keeps _ _ _ keep x (x + hop d a - hop d b)
  rw [ite_eq_right ne, cross_two _ _ W ab] at p q
  have f1 : first (fun _ _ => (1 : ℂ)) d a b x = 1 := by simp [first]
  have f2 : second (fun _ _ => (1 : ℂ)) d a b x = 1 := by simp [second]
  rw [f1, f2, one_smul, one_smul] at p
  have e : (A (flip b))ᴴ * A (flip a) = -((A a)ᴴ * A b) := eq_neg_of_add_eq_zero_right p
  rw [e, smul_neg, ← sub_eq_add_neg, ← sub_smul] at q
  have z := (smul_eq_zero.1 q).resolve_left (sub_ne_zero.2 flux)
  exact ⟨z, by rw [e, z, neg_zero]⟩

/-- **Two opposite hops** are orthogonal with no phase. -/
theorem opposite (W : Wide d) (free : Keeps (hop d) (fun _ _ => 1) A) (a : Way) : (A a)ᴴ * A (flip a) = 0 := by
  have nf : a ≠ flip a := fun h => by have := congrArg Prod.snd h; simp [flip] at this
  have ne : (0 : X) ≠ hop d a - hop d (flip a) := fun h => nf (W.1 (sub_eq_zero.1 h.symm))
  have q := cross_of_keeps _ _ _ free 0 (hop d a - hop d (flip a))
  rw [ite_eq_right ne] at q
  rw [← q]
  have k (c f : Way) : (0 : X) + hop d c = hop d a - hop d (flip a) + hop d f ↔ c = a ∧ f = flip a := by
    constructor
    · intro h
      have h' : hop d c - hop d f = hop d a - hop d (flip a) := by rw [zero_add] at h; rw [h]; abel
      rcases W.2 a (flip a) nf c f h' with r | r
      · exact r
      · rw [flip_flip] at r; exact r
    · rintro ⟨rfl, rfl⟩; abel
  simp only [cross, k, ite_and, star_one, one_mul, one_smul]
  simp

/-- **All six.** -/
theorem all_orthogonal (W : Wide d) (free : Keeps (hop d) (fun _ _ => 1) A) (keep : Keeps (hop d) θ A) (flux : ∀ a b : Way, a.1 ≠ b.1 → ∃ x, first θ d a b x ≠ second θ d a b x) (a b : Way) (ab : a ≠ b) : (A a)ᴴ * A b = 0 := by
  by_cases h : a.1 = b.1
  · have : b = flip a := by
      obtain ⟨i, s⟩ := a; obtain ⟨j, t⟩ := b
      simp only at h; subst h
      cases s <;> cases t <;> simp_all [flip]
    rw [this]; exact opposite A W free a
  · obtain ⟨x, hx⟩ := flux a b h
    exact (forced θ A W free keep h x hx).1

end cubic

/-! ## The walk fails -/

open ForwardStep ConcreteFermion

/-- The parts of `ForwardStep.walk`. -/
def walkPart (a : Way) : Spin := (2 : ℂ)⁻¹ • if a.2 then forward a.1 else back a.1

theorem overlap_add {X n : Type*} [Fintype X] [Fintype n] (φ ψ χ : X → n → ℂ) : overlap (φ + ψ) χ = overlap φ χ + overlap ψ χ ∧ overlap χ (φ + ψ) = overlap χ φ + overlap χ ψ := by
  constructor <;> simp [overlap, sum_add_distrib, add_dotProduct, dotProduct_add]

theorem step_add {X D n : Type*} [AddCommGroup X] [Fintype D] [Fintype n] (e : D → X) (θ : D → X → ℂ) (A : D → Matrix n n ℂ) (φ ψ : X → n → ℂ) :
    step e θ A (φ + ψ) = step e θ A φ + step e θ A ψ := by
  funext y; simp [step, mulVec_add, sum_add_distrib]

/-- The phase `−1` on the one link from the origin along the first axis, read from both ends. -/
def bent (a : Way) (x : Six) : ℂ := if (a = (0, true) ∧ x = 0) ∨ (a = (0, false) ∧ x = sixHop 0) then -1 else 1

/-- It is a phase of a link: there and back is `1`. -/
theorem bent_link (a : Way) (x : Six) : bent (flip a) (x + hop sixHop a) * bent a x = 1 ∧ star (bent a x) * bent a x = 1 := by
  have h : ∀ (a : Way) (x : Six), ((flip a = (0, true) ∧ x + hop sixHop a = 0) ∨ (flip a = (0, false) ∧ x + hop sixHop a = sixHop 0)) ↔ ((a = (0, true) ∧ x = 0) ∨ (a = (0, false) ∧ x = sixHop 0)) := by decide +kernel
  unfold bent
  simp only [h]
  split_ifs <;> norm_num

theorem corner_entry : ((walkPart (0, true))ᴴ * walkPart (1, true)) 0 0 = Complex.I * ((1 / 12 + √3 / 36 : ℝ) : ℂ) := by
  have a2 : ((√3 : ℝ) : ℂ)⁻¹ ^ 2 = 3⁻¹ := by rw [inv_pow]; congr 1; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have b2 : ((√2 : ℝ) : ℂ)⁻¹ ^ 2 = 2⁻¹ := by rw [inv_pow]; congr 1; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have cb : (starRingEnd ℂ) ((√2 : ℝ) : ℂ)⁻¹ = ((√2 : ℝ) : ℂ)⁻¹ := by rw [← Complex.ofReal_inv, Complex.conj_ofReal]
  have ca : (starRingEnd ℂ) ((√3 : ℝ) : ℂ)⁻¹ = ((√3 : ℝ) : ℂ)⁻¹ := by rw [← Complex.ofReal_inv, Complex.conj_ofReal]
  have c2 : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
  have c3 : (starRingEnd ℂ) 3 = 3 := map_ofNat _ 3
  have I3 : Complex.I ^ 3 = -Complex.I := Complex.I_pow_three
  have t : ((1 / 12 + √3 / 36 : ℝ) : ℂ) = 1 / 12 + ((√3 : ℝ) : ℂ)⁻¹ / 12 := by
    have : √3 = 3 * (√3)⁻¹ := by
      have := (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'
      field_simp; rw [Real.sq_sqrt (by norm_num)]
    rw [show 1 / 12 + √3 / 36 = 1 / 12 + (√3)⁻¹ / 12 by linarith]; push_cast; rfl
  rw [t]
  simp only [walkPart, ite_true, forward, mul_inv]
  generalize ((√3 : ℝ) : ℂ)⁻¹ = r at a2 ca ⊢
  generalize ((√2 : ℝ) : ℂ)⁻¹ = b at b2 cb ⊢
  simp [Matrix.mul_apply, Fin.sum_univ_four, side, alpha, beta, gamma, ca, cb, c2, c3]
  ring_nf
  simp only [Complex.I_sq, I3, a2, b2]
  ring

set_option maxHeartbeats 3200000 in
theorem parts_one : ∑ a, (walkPart a)ᴴ * walkPart a = 1 := by
  have a2 : ((√3 : ℝ) : ℂ)⁻¹ ^ 2 = 3⁻¹ := by rw [inv_pow]; congr 1; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have b2 : ((√2 : ℝ) : ℂ)⁻¹ ^ 2 = 2⁻¹ := by rw [inv_pow]; congr 1; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have cb : (starRingEnd ℂ) ((√2 : ℝ) : ℂ)⁻¹ = ((√2 : ℝ) : ℂ)⁻¹ := by rw [← Complex.ofReal_inv, Complex.conj_ofReal]
  have ca : (starRingEnd ℂ) ((√3 : ℝ) : ℂ)⁻¹ = ((√3 : ℝ) : ℂ)⁻¹ := by rw [← Complex.ofReal_inv, Complex.conj_ofReal]
  have c2 : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
  have c3 : (starRingEnd ℂ) 3 = 3 := map_ofNat _ 3
  have I3 : Complex.I ^ 3 = -Complex.I := Complex.I_pow_three
  simp only [walkPart, forward, back, mul_inv, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, ite_true, Bool.false_eq_true, ite_false]
  generalize ((√3 : ℝ) : ℂ)⁻¹ = r at a2 ca ⊢
  generalize ((√2 : ℝ) : ℂ)⁻¹ = b at b2 cb ⊢
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, side, alpha, beta, gamma, ca, cb, c2, c3] <;> ring_nf <;> (try simp only [Complex.I_sq, Complex.I_pow_four, a2, b2]) <;> (try ring)

section
variable {X n : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] [Fintype n] [DecidableEq n] (d : Fin 3 → X) (θ : Way → X → ℂ) (A : Way → Matrix n n ℂ)

omit [Fintype X] in
theorem cross_self (inj : Function.Injective (hop d)) (u : ∀ a x, star (θ a x) * θ a x = 1) (one : ∑ a, (A a)ᴴ * A a = 1) (x : X) : cross (hop d) θ A x x = 1 := by
  rw [← one]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single a (fun b _ h => by simp [inj.ne (Ne.symm h)]) (by simp)]
  simp [show (starRingEnd ℂ) (θ a x) * θ a x = 1 from u a x]

omit [Fintype X] [DecidableEq n] in
theorem cross_star (x z : X) : (cross (hop d) θ A x z)ᴴ = cross (hop d) θ A z x := by
  simp only [cross, conjTranspose_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases h : x + hop d b = z + hop d a
  · simp [h, conjTranspose_smul, conjTranspose_mul, mul_comm]
  · simp [h, Ne.symm h]
end

theorem parts_cancel : (walkPart (flip (1, true)))ᴴ * walkPart (flip (0, true)) = -((walkPart (0, true))ᴴ * walkPart (1, true)) := by
  have := (ShortestWave.crossing.2 1).2 rfl
  rw [one_smul] at this
  exact eq_neg_of_add_eq_zero_right this

/-- The norm of a carrier at two places, read from the parts `cross`. -/
theorem pair_norm {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] (e : Way → X) (θ : Way → X → ℂ) (A : Way → Spin) (x z : X) {r : ℂ} (h2 : r * r = 1 / 2) (sr : (starRingEnd ℂ) r = r) :
    let φ : X → Fin 4 → ℂ := place x (Pi.single 0 r) + place z (Pi.single 0 (Complex.I * r))
    overlap (step e θ A φ) (step e θ A φ) = 1 / 2 * (cross e θ A x x 0 0 + cross e θ A z z 0 0) + Complex.I / 2 * (cross e θ A x z 0 0 - cross e θ A z x 0 0) := by
  intro φ
  have en (M : Spin) (p q : ℂ) : star (Pi.single 0 p : Fin 4 → ℂ) ⬝ᵥ (M *ᵥ Pi.single 0 q) = star p * M 0 0 * q := by
    simp; ring
  simp only [φ, step_add, (overlap_add _ _ _).1, (overlap_add _ _ _).2, overlap_places, en]
  simp only [star_mul', RCLike.star_def, sr, Complex.conj_I]
  linear_combination (cross e θ A x x 0 0 - Complex.I ^ 2 * cross e θ A z z 0 0 + Complex.I * (cross e θ A x z 0 0 - cross e θ A z x 0 0)) * h2 - 1 / 2 * cross e θ A z z 0 0 * Complex.I_sq

/-- **The walk loses the norm where a square has a phase.** A carrier at two places, `(e₀ at 0) + (i e₀ at x)` over `√2`. -/
theorem walk_loses : let φ : Six → Fin 4 → ℂ := place 0 (Pi.single 0 (((√2)⁻¹ : ℝ) : ℂ)) + place (hop sixHop (0, true) - hop sixHop (1, true)) (Pi.single 0 (Complex.I * (((√2)⁻¹ : ℝ) : ℂ)))
    overlap φ φ = 1 ∧ overlap (step (hop sixHop) bent walkPart φ) (step (hop sixHop) bent walkPart φ) = (((21 + √3) / 18 : ℝ) : ℂ) := by
  intro φ
  have h2 : ((((√2)⁻¹ : ℝ) : ℂ)) * (((√2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have sr : (starRingEnd ℂ) (((√2)⁻¹ : ℝ) : ℂ) = (((√2)⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
  have ne : (0 : Six) ≠ hop sixHop (0, true) - hop sixHop (1, true) := by decide +kernel
  have o (x y : Six) (v w : Fin 4 → ℂ) : overlap (place x v) (place y w) = if x = y then star v ⬝ᵥ w else 0 := by
    unfold overlap place
    by_cases k : x = y
    · subst k; rw [sum_eq_single x (fun y _ g => by simp [g]) (by simp)]; simp
    · rw [sum_eq_single x (fun y _ g => by simp [g]) (by simp)]; simp [k]
  constructor
  · simp only [φ, (overlap_add _ _ _).1, (overlap_add _ _ _).2, o, ne, Ne.symm ne, ite_true, ite_false]
    generalize (((√2)⁻¹ : ℝ) : ℂ) = r at h2 sr
    simp [sr]
    linear_combination (1 - Complex.I ^ 2) * h2 - (1 / 2) * Complex.I_sq
  · have u (a : Way) (x : Six) := (bent_link a x).2
    have c1 := cross_two bent walkPart six_wide (a := (0, true)) (b := (1, true)) (by decide) 0
    rw [zero_add, parts_cancel] at c1
    have f1 : first bent sixHop (0, true) (1, true) 0 = -1 := by
      have : ¬((((1, true) : Way) = (0, true) ∧ 0 + hop sixHop (0, true) - hop sixHop (1, true) = 0) ∨ (((1, true) : Way) = (0, false) ∧ 0 + hop sixHop (0, true) - hop sixHop (1, true) = sixHop 0)) := by decide +kernel
      unfold first bent; rw [ite_eq_right this]; simp
    have f2 : second bent sixHop (0, true) (1, true) 0 = 1 := by
      have t1 : ¬((flip (1, true) = (0, true) ∧ (0 : Six) = 0) ∨ (flip (1, true) = (0, false) ∧ (0 : Six) = sixHop 0)) := by decide +kernel
      have t2 : ¬((flip (0, true) = (0, true) ∧ 0 + hop sixHop (0, true) - hop sixHop (1, true) = 0) ∨ (flip (0, true) = (0, false) ∧ 0 + hop sixHop (0, true) - hop sixHop (1, true) = sixHop 0)) := by decide +kernel
      unfold second bent; rw [ite_eq_right t1, ite_eq_right t2]; simp
    rw [f1, f2] at c1
    have e00 : (cross (hop sixHop) bent walkPart 0 (hop sixHop (0, true) - hop sixHop (1, true))) 0 0 = -2 * (Complex.I * ((1 / 12 + √3 / 36 : ℝ) : ℂ)) := by
      rw [c1, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.neg_apply, corner_entry]; simp only [smul_eq_mul]; ring
    have e00' : (cross (hop sixHop) bent walkPart (hop sixHop (0, true) - hop sixHop (1, true)) 0) 0 0 = 2 * (Complex.I * ((1 / 12 + √3 / 36 : ℝ) : ℂ)) := by
      rw [← cross_star, conjTranspose_apply, e00]
      simp only [star_mul', star_neg, RCLike.star_def, Complex.conj_I, Complex.conj_ofReal, map_ofNat]; ring
    rw [pair_norm _ _ _ _ _ h2 sr, cross_self sixHop bent walkPart six_wide.1 u parts_one, cross_self sixHop bent walkPart six_wide.1 u parts_one, e00, e00', Matrix.one_apply_eq]
    push_cast
    generalize ((√3 : ℝ) : ℂ) = q
    linear_combination (-2 * (1 / 12 + q / 36)) * Complex.I_sq

/-! ## A record on the link -/

section record
variable {X : Type*} [AddCommGroup X] [DecidableEq X] (d : Fin 3 → X)

/-- **The hop writes its unit** on the link that it uses (`WholeRate.carry`), and the hop back takes it off. -/
def writes (a : Way) (x : X) (m : Fin 3 → X → ℤ) : Fin 3 → X → ℤ := if a.2 then WholeRate.carry a.1 x m else fun i y => m i y + if i = a.1 ∧ y = x - d a.1 then 1 else 0

theorem writes_back (a : Way) (x : X) (m : Fin 3 → X → ℤ) : writes d (flip a) (x + hop d a) (writes d a x m) = m := by
  obtain ⟨j, s⟩ := a
  cases s <;> funext i y <;> simp [writes, flip, hop, WholeRate.carry, sub_eq_add_neg]

/-- **Gauss.** The hop moves one unit of charge. -/
theorem writes_gauss (a : Way) (x y : X) (m : Fin 3 → X → ℤ) : WholeRate.out d (writes d a x m) y = WholeRate.out d m y + ((if y = x + hop d a then 1 else 0) - if y = x then 1 else 0) := by
  obtain ⟨j, s⟩ := a
  cases s
  · have h := WholeRate.carry_gauss d j (x - d j) y (writes d (j, false) x m)
    have r : WholeRate.carry j (x - d j) (writes d (j, false) x m) = m := by funext i z; simp [writes, WholeRate.carry]
    rw [r, sub_add_cancel] at h
    simp only [hop, Bool.false_eq_true, ite_false, ← sub_eq_add_neg]
    linarith
  · simpa [writes, hop] using WholeRate.carry_gauss d j x y m

variable [Fintype X] {n : Type*} [Fintype n] [DecidableEq n] (A : Way → Matrix n n ℂ)

/-- A carrier at `x` with the links in the state `m`, after one tick in which each hop writes on its link. -/
def sent (x : X) (m : Fin 3 → X → ℤ) (v : n → ℂ) (s : X × (Fin 3 → X → ℤ)) : n → ℂ := ∑ a, if s = (x + hop d a, writes d a x m) then A a *ᵥ v else 0

omit [DecidableEq n] in
/-- **What two such states have in common** after the tick: only the ways that end at one place with one state of the links. -/
theorem sent_overlap (x z : X) (m m' : Fin 3 → X → ℤ) (v w : n → ℂ) : ∑' s, star (sent d A x m v s) ⬝ᵥ sent d A z m' w s =
    ∑ a, ∑ b, if (x + hop d a, writes d a x m) = (z + hop d b, writes d b z m') then star v ⬝ᵥ (((A a)ᴴ * A b) *ᵥ w) else 0 := by
  have t (a b : Way) : HasSum (fun s : X × (Fin 3 → X → ℤ) => star (if s = (x + hop d a, writes d a x m) then A a *ᵥ v else 0) ⬝ᵥ (if s = (z + hop d b, writes d b z m') then A b *ᵥ w else 0))
      (if (x + hop d a, writes d a x m) = (z + hop d b, writes d b z m') then star v ⬝ᵥ (((A a)ᴴ * A b) *ᵥ w) else 0) := by
    have h := hasSum_single (x + hop d a, writes d a x m) (f := fun s : X × (Fin 3 → X → ℤ) => star (if s = (x + hop d a, writes d a x m) then A a *ᵥ v else 0) ⬝ᵥ (if s = (z + hop d b, writes d b z m') then A b *ᵥ w else 0))
      (fun s h => by simp only [h, ite_false, star_zero, zero_dotProduct])
    simp only [ite_true] at h
    by_cases k : (x + hop d a, writes d a x m) = (z + hop d b, writes d b z m')
    · rw [ite_eq_left k] at h ⊢
      rwa [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
    · rw [ite_eq_right k] at h ⊢
      rwa [dotProduct_zero] at h
  have : HasSum (fun s => star (sent d A x m v s) ⬝ᵥ sent d A z m' w s) (∑ a, ∑ b, if (x + hop d a, writes d a x m) = (z + hop d b, writes d b z m') then star v ⬝ᵥ (((A a)ᴴ * A b) *ᵥ w) else 0) := by
    convert hasSum_sum fun a (_ : a ∈ univ) => hasSum_sum fun b (_ : b ∈ univ) => t a b using 1
    funext s
    rw [sent, sent, star_sum, sum_dotProduct]
    exact sum_congr rfl fun a _ => dotProduct_sum _ _ _
  exact this.tsum_eq

variable {d}

/-- The state of the links for the second place: the two ways that go to `x + a` end alike. -/
def other (d : Fin 3 → X) (x : X) (m : Fin 3 → X → ℤ) : Fin 3 → X → ℤ := fun i y => WholeRate.carry 0 x m i y + if i = 1 ∧ y = x + d 0 - d 1 then 1 else 0

omit [Fintype X] in
/-- **Both obey one law of Gauss**: the divergence less the charge is the same. -/
theorem record_law (x y : X) (m : Fin 3 → X → ℤ) :
    WholeRate.out d (other d x m) y - (if y = x + d 0 - d 1 then 1 else 0) = WholeRate.out d m y - if y = x then 1 else 0 := by
  have h := WholeRate.carry_gauss d 1 (x + d 0 - d 1) y (other d x m)
  have r : WholeRate.carry 1 (x + d 0 - d 1) (other d x m) = WholeRate.carry 0 x m := by funext i z; simp [other, WholeRate.carry]
  rw [r, WholeRate.carry_gauss, sub_add_cancel] at h
  linarith

omit [DecidableEq n] in
/-- **A record does not mend it.** The two inputs have nothing in common, being at two places. After the tick they have in common the one part that was cancelled before. -/
theorem record_breaks (W : Wide d) (x : X) (m : Fin 3 → X → ℤ) (v w : n → ℂ) :
    ∑' s, star (sent d A x m v s) ⬝ᵥ sent d A (x + d 0 - d 1) (other d x m) w s = star v ⬝ᵥ (((A (0, true))ᴴ * A (1, true)) *ᵥ w) := by
  have d1 : d 1 ≠ 0 := fun h => by
    have := W.1 (show hop d (1, true) = hop d (1, false) by simp [hop, h])
    exact absurd this (by decide)
  have k (a b : Way) : (x + hop d a, writes d a x m) = (x + d 0 - d 1 + hop d b, writes d b (x + d 0 - d 1) (other d x m)) ↔ a = (0, true) ∧ b = (1, true) := by
    constructor
    · intro h
      obtain ⟨p, q⟩ := Prod.mk.inj h
      have p' : hop d a - hop d b = hop d (0, true) - hop d (1, true) := by
        have := congrArg (fun t => t - x - hop d b) p
        rw [show x + hop d a - x - hop d b = hop d a - hop d b by abel] at this
        rw [this]; simp only [hop, ite_true]; abel
      rcases W.2 (0, true) (1, true) (by decide) a b p' with r | ⟨rfl, rfl⟩
      · exact r
      · have := congrFun (congrFun q 0) x
        simp [writes, flip, other, WholeRate.carry] at this
        have e : x = x + d 0 - d 1 - d 0 := by by_contra n; simp [n] at this; omega
        exact absurd (by have := congrArg (fun t => x - t) e; simp only [sub_self] at this; rw [this]; abel : d 1 = 0) d1
    · rintro ⟨rfl, rfl⟩
      refine Prod.ext (by simp [hop]) ?_
      funext i y; simp [writes, other, WholeRate.carry]
  simp only [sent_overlap, k]
  rw [sum_eq_single (0, true) (fun a _ h => by simp [h]) (by simp), sum_eq_single (1, true) (fun b _ h => by simp [h]) (by simp)]
  simp

end record

/-! ## The joint step -/

section joint
variable {X : Type*} [AddCommGroup X] [DecidableEq X] (d : Fin 3 → X) {I : Type*} [Fintype I] [DecidableEq I]

/-- A place, the state of all links, the direction that the node holds, and what else it has. -/
abbrev All (X I : Type*) := (X × (Fin 3 → X → ℤ)) × (Way × I)

/-- **The hop with its record.** The carrier goes the way that it holds, writes on the link, and then holds the way back. -/
def swap (s : All X I) : All X I := ((s.1.1 + hop d s.2.1, writes d s.2.1 s.1.1 s.1.2), (flip s.2.1, s.2.2))

omit [Fintype I] [DecidableEq I] in
/-- **It is its own inverse.** So no two states end alike. -/
theorem swap_swap (s : All X I) : swap d (swap d s) = s := by
  obtain ⟨⟨x, m⟩, a, i⟩ := s
  simp only [swap, writes_back, flip_flip, hop_flip, add_neg_cancel_right]

def swapEquiv : All X I ≃ All X I := ⟨swap d, swap d, swap_swap d, swap_swap d⟩

/-- The unitary at the place. -/
def coin (G : Matrix (Way × I) (Way × I) ℂ) (ψ : All X I → ℂ) : All X I → ℂ := fun s => (G *ᵥ fun c => ψ (s.1, c)) s.2

/-- **One tick of matter and links together**, with a unitary at each place that may read the links. -/
def jointAt (G : X × (Fin 3 → X → ℤ) → Matrix (Way × I) (Way × I) ℂ) (ψ : All X I → ℂ) : All X I → ℂ := fun s => coin (G (swap d s).1) ψ (swap d s)

/-- The same with one unitary for all places and all states of the links. -/
def joint (G : Matrix (Way × I) (Way × I) ℂ) (ψ : All X I → ℂ) : All X I → ℂ := jointAt d (fun _ => G) ψ

/-- The whole norm, squared. -/
def weight (ψ : All X I → ℂ) : ℝ≥0∞ := ∑' s, ENNReal.ofReal (‖ψ s‖ ^ 2)

theorem dot_norm {n : Type*} [Fintype n] (v : n → ℂ) : star v ⬝ᵥ v = ((∑ c, ‖v c‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul']; push_cast; rfl

/-- **The norm of matter and links together is kept**, for each unitary at the place. -/
theorem joint_norm {G : Matrix (Way × I) (Way × I) ℂ} (hG : Gᴴ * G = 1) (ψ : All X I → ℂ) : weight (joint d G ψ) = weight ψ := by
  have a : weight (joint d G ψ) = weight (coin G ψ) := (swapEquiv d).tsum_eq fun s => ENNReal.ofReal (‖coin G ψ s‖ ^ 2)
  have p (φ : All X I → ℂ) : weight φ = ∑' b, ∑ c, ENNReal.ofReal (‖φ (b, c)‖ ^ 2) := by
    unfold weight
    rw [ENNReal.tsum_prod' (f := fun s : All X I => ENNReal.ofReal (‖φ s‖ ^ 2))]
    exact tsum_congr fun b => tsum_fintype _
  rw [a, p, p]
  refine tsum_congr fun b => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  congr 1
  have h : star (G *ᵥ fun c => ψ (b, c)) ⬝ᵥ (G *ᵥ fun c => ψ (b, c)) = star (fun c => ψ (b, c)) ⬝ᵥ fun c => ψ (b, c) := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hG, one_mulVec]
  rw [dot_norm, dot_norm] at h
  exact_mod_cast h

/-- **It can be undone.** -/
theorem joint_back {G : Matrix (Way × I) (Way × I) ℂ} (hG : Gᴴ * G = 1) (ψ : All X I → ℂ) : coin Gᴴ (fun s => joint d G ψ (swap d s)) = ψ := by
  funext s
  simp only [joint, jointAt, swap_swap, coin, mulVec_mulVec]
  change ((Gᴴ * G) *ᵥ fun c => ψ (s.1, c)) s.2 = _
  rw [hG, one_mulVec]

omit [DecidableEq I] in
/-- **Gauss is kept exactly.** `ρ` is the charge that does not move. -/
theorem joint_gauss (G : Matrix (Way × I) (Way × I) ℂ) (ρ : X → ℤ) (ψ : All X I → ℂ) (law : ∀ s, ψ s ≠ 0 → ∀ y, WholeRate.out d s.1.2 y = ρ y + if y = s.1.1 then 1 else 0)
    (s : All X I) (h : joint d G ψ s ≠ 0) (y : X) : WholeRate.out d s.1.2 y = ρ y + if y = s.1.1 then 1 else 0 := by
  obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ c, G (swap d s).2 c * ψ ((swap d s).1, c) ≠ 0 from h)
  have l : WholeRate.out d (writes d s.2.1 s.1.1 s.1.2) y = ρ y + if y = s.1.1 + hop d s.2.1 then 1 else 0 := law _ (right_ne_zero_of_mul hc) y
  rw [writes_gauss] at l
  linear_combination l

end joint

/-- **The unitary that treats all six directions alike.** -/
def grover : Matrix Way Way ℂ := fun a b => 1 / 3 - if a = b then 1 else 0

theorem grover_square : grover * grover = 1 ∧ groverᴴ = grover := by
  constructor
  · ext a b
    simp only [Matrix.mul_apply, grover, sub_mul, mul_sub, sum_sub_distrib, Matrix.one_apply]
    simp
    split_ifs <;> norm_num
  · ext a b
    by_cases h : a = b
    · subst h; simp [grover, conjTranspose_apply]
    · simp [grover, conjTranspose_apply, h, Ne.symm h]

theorem grover_symmetric (σ : Equiv.Perm Way) (a b : Way) : grover (σ a) (σ b) = grover a b := by simp [grover]

/-! ## The free waves -/

section sector
variable {R N : Type*} [Fintype R] [DecidableEq R] [Fintype N] [DecidableEq N] {S : Matrix R R ℂ} {T : Matrix R N ℂ}

/-- A hop `S` that is its own inverse, after the unitary that turns about the states `T`. -/
def turn (S : Matrix R R ℂ) (T : Matrix R N ℂ) : Matrix R R ℂ := S * ((2 : ℂ) • (T * Tᴴ) - 1)

/-- **The sector is kept**, for any `S`, so for all phases on the links that do not change: `T` goes to `S T`, -/
theorem sector_first (t : Tᴴ * T = 1) : turn S T * T = S * T := by
  rw [turn, Matrix.mul_assoc, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, t, Matrix.mul_one, Matrix.one_mul, two_smul, add_sub_cancel_right]

omit [DecidableEq N] in
/-- and `S T` goes to the two of them. `Tᴴ S T` is the mean over the six neighbours, with the phases of the links. -/
theorem sector_second (s : S * S = 1) : turn S T * (S * T) = (2 : ℂ) • (S * T * (Tᴴ * S * T)) - T := by
  rw [turn, Matrix.mul_assoc, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc S S T, s, Matrix.one_mul]
  simp only [Matrix.mul_assoc]

/-- **The old waves are in the sector.** `w` is any unitary with `w + wᴴ = 2c`. -/
theorem carries_of (s : S * S = 1) (sh : Sᴴ = S) (t : Tᴴ * T = 1) {c : ℝ} (m : Tᴴ * S * T = (c : ℂ) • 1) {w : Matrix N N ℂ} (hw : wᴴ * w = 1) (dw : w + wᴴ = ((2 * c : ℝ) : ℂ) • 1) :
    turn S T * (T - S * T * w) = (T - S * T * w) * w ∧ (T - S * T * w)ᴴ * (T - S * T * w) = ((2 * (1 - c ^ 2) : ℝ) : ℂ) • 1 := by
  have wh : wᴴ = ((2 * c : ℝ) : ℂ) • 1 - w := by rw [← dw]; abel
  have w2 : w * w = ((2 * c : ℝ) : ℂ) • w - 1 := by
    have := hw; rw [wh, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at this; rw [← this]; abel
  constructor
  · rw [Matrix.mul_sub, ← Matrix.mul_assoc (turn S T), sector_first t, sector_second s, m, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc (S * T) w w, w2]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_sub, smul_smul]
    push_cast; abel
  · have a : (S * T)ᴴ * (S * T) = 1 := by rw [conjTranspose_mul, sh, Matrix.mul_assoc, ← Matrix.mul_assoc S S T, s, Matrix.one_mul, t]
    have b : Tᴴ * (S * T) = (c : ℂ) • 1 := by rw [← Matrix.mul_assoc, m]
    have b' : (S * T)ᴴ * T = (c : ℂ) • 1 := by rw [conjTranspose_mul, sh, m]
    rw [conjTranspose_sub, conjTranspose_mul _ w, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, t, ← Matrix.mul_assoc Tᴴ, b, Matrix.mul_assoc wᴴ, b', Matrix.mul_assoc wᴴ, ← Matrix.mul_assoc (S * T)ᴴ, a, Matrix.one_mul, hw]
    have : (1 : Matrix N N ℂ) - (c : ℂ) • 1 * w - (wᴴ * (c : ℂ) • 1 - 1) = (2 : ℂ) • 1 - (c : ℂ) • (w + wᴴ) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_add, two_smul]; abel
    rw [this, dw, smul_smul, ← sub_smul]; congr 1; push_cast; ring

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The phase of the hop along `a` for a wave. -/
def ph (k : Fin 3 → ℝ) (a : Way) : ℂ := Complex.exp (Complex.I * ((if a.2 then k a.1 else -k a.1 : ℝ) : ℂ))

/-- The exchange of two sides with the angle `μ`. -/
def bridge2 (μ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![(Real.cos μ : ℂ), Real.sin μ; Real.sin μ, -Real.cos μ]

/-- The hop on the direction alone: it turns it round and gives the phase. -/
def hopDir (k : Fin 3 → ℝ) : Matrix Way Way ℂ := fun a b => if a = flip b then ph k b else 0

/-- The hop for a wave: it reads the direction, turns it round, and exchanges the sides. -/
def hopWave (m : Type*) [DecidableEq m] (μ : ℝ) (k : Fin 3 → ℝ) : Matrix ((Way × Fin 2) × m) ((Way × Fin 2) × m) ℂ := (hopDir k ⊗ₖ bridge2 μ) ⊗ₖ (1 : Matrix m m ℂ)

/-- All directions alike, on the first side. -/
def even (m : Type*) [DecidableEq m] : Matrix ((Way × Fin 2) × m) m ℂ := fun s j => if s.1.2 = 0 ∧ s.2 = j then ((√6)⁻¹ : ℝ) else 0

theorem ph_flip (k : Fin 3 → ℝ) (a : Way) : ph k (flip a) = star (ph k a) ∧ ph k (flip a) * ph k a = 1 := by
  obtain ⟨j, s⟩ := a
  cases s <;> simp [ph, flip, ← Complex.exp_conj, ← Complex.exp_add]

theorem hopWave_self (μ : ℝ) (k : Fin 3 → ℝ) : hopWave m μ k * hopWave m μ k = 1 ∧ (hopWave m μ k)ᴴ = hopWave m μ k := by
  have fl (a b : Way) : a = flip b ↔ b = flip a := by constructor <;> rintro rfl <;> rw [flip_flip]
  have d1 : hopDir k * hopDir k = 1 := by
    ext a b
    simp only [Matrix.mul_apply, hopDir, mul_ite, mul_zero, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, flip_flip, (ph_flip k b).2, Matrix.one_apply]
  have d2 : (hopDir k)ᴴ = hopDir k := by
    ext a b
    by_cases h : a = flip b
    · subst h; simp only [conjTranspose_apply, hopDir, flip_flip, ite_true, (ph_flip k b).1, star_star]
    · have : ¬b = flip a := fun g => h ((fl b a).1 g)
      simp [conjTranspose_apply, hopDir, h, this]
  have sc : Complex.sin μ ^ 2 + Complex.cos μ ^ 2 = 1 := Complex.sin_sq_add_cos_sq _
  have b1 : bridge2 μ * bridge2 μ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [bridge2, Matrix.mul_apply, Fin.sum_univ_two] <;> simp <;> first | linear_combination sc | ring
  have b2 : (bridge2 μ)ᴴ = bridge2 μ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [bridge2, conjTranspose_apply] <;> simp [-Complex.ofReal_sin, -Complex.ofReal_cos]
  constructor
  · rw [hopWave, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, d1, b1, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  · rw [hopWave, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, d2, b2, conjTranspose_one]

theorem six_share : (((√6)⁻¹ : ℝ) : ℂ) * (((√6)⁻¹ : ℝ) : ℂ) = 1 / 6 := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem even_iso : (even m)ᴴ * even m = 1 := by
  ext i j
  have sr : (starRingEnd ℂ) (((√6)⁻¹ : ℝ) : ℂ) = (((√6)⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
  simp only [Matrix.mul_apply, conjTranspose_apply, even, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, Fintype.sum_bool, ite_and, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp only [apply_ite, star_zero, RCLike.star_def, sr]
    simp [-Complex.ofReal_inv, six_share]; norm_num
  · simp [h, Ne.symm h]

theorem even_mean (μ : ℝ) (k : Fin 3 → ℝ) : (even m)ᴴ * hopWave m μ k * even m = ((Real.cos μ * mean k : ℝ) : ℂ) • 1 := by
  have sr : (starRingEnd ℂ) (((√6)⁻¹ : ℝ) : ℂ) = (((√6)⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
  have r1 (s : (Way × Fin 2) × m) (j : m) : (hopWave m μ k * even m) s j = if s.2 = j then (((√6)⁻¹ : ℝ) : ℂ) * (ph k (flip s.1.1) * bridge2 μ s.1.2 0) else 0 := by
    obtain ⟨⟨a, p⟩, i⟩ := s
    have fl (c : Way) : a = flip c ↔ c = flip a := by constructor <;> rintro rfl <;> rw [flip_flip]
    rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single (flip a, 0)]
    · rw [sum_eq_single i (fun l _ h => by simp [hopWave, Matrix.kroneckerMap_apply, Ne.symm h]) (by simp)]
      simp only [hopWave, Matrix.kroneckerMap_apply, hopDir, even, flip_flip, ite_true, Matrix.one_apply_eq, mul_one, true_and]
      split_ifs <;> ring
    · rintro ⟨c, q⟩ - h
      refine sum_eq_zero fun l _ => ?_
      by_cases q0 : q = 0
      · have : ¬a = flip c := fun g => h (by rw [q0, (fl c).1 g])
        simp [hopWave, Matrix.kroneckerMap_apply, hopDir, this]
      · simp [even, q0]
    · simp
  have e (x : ℝ) : Complex.exp (Complex.I * x) + Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) = 2 * (Real.cos x : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]; push_cast; ring_nf
  ext i j
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [r1, conjTranspose_apply, even]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have one (a : Way) : ∑ p : Fin 2, ∑ l : m, star (if p = 0 ∧ l = i then (((√6)⁻¹ : ℝ) : ℂ) else 0) * (if l = j then (((√6)⁻¹ : ℝ) : ℂ) * (ph k (flip a) * bridge2 μ p 0) else 0)
      = if i = j then 1 / 6 * (ph k (flip a) * Real.cos μ) else 0 := by
    rw [Fin.sum_univ_two, sum_eq_single i (fun l _ h => by simp [h]) (by simp)]
    by_cases h : i = j
    · subst h
      simp only [ite_true, true_and, RCLike.star_def, sr, bridge2]
      simp [-Complex.ofReal_inv]
      linear_combination (ph k (flip a) * Complex.cos μ) * six_share
    · simp [h]
  rw [sum_congr rfl fun a _ => one a]
  by_cases h : i = j
  · subst h
    simp only [ite_true, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [← mul_sum, ← sum_mul, Fintype.sum_prod_type]
    have g (l : Fin 3) : ∑ b, ph k (flip (l, b)) = 2 * (Real.cos (k l) : ℂ) := by
      rw [Fintype.sum_bool, ← e, add_comm]; simp [ph, flip]
    rw [sum_congr rfl fun l _ => g l, Fin.sum_univ_three, mean]
    push_cast; ring
  · simp [h]

/-- **The free waves of matter are a sector of the joint step**, for the massless walk (`μ = 0`), with a map of a few hops that has no zero where the wave is not at rest. -/
theorem carries (k : Fin 3 → ℝ) : let J := even (Fin 4) - hopWave (Fin 4) 0 k * even (Fin 4) * walk k
    turn (hopWave (Fin 4) 0 k) (even (Fin 4)) * J = J * walk k ∧ Jᴴ * J = ((2 * (1 - mean k ^ 2) : ℝ) : ℂ) • 1 := by
  have h := carries_of (hopWave_self (m := Fin 4) 0 k).1 (hopWave_self 0 k).2 even_iso (even_mean 0 k) (walk_unitary k) (by rw [walk_double, Real.cos_zero, one_mul])
  simpa using h

/-- **And with mass**, for the walk of two sectors. The map has no zero at any momentum, since `cos² μ < 1`. -/
theorem carries_mass (μ : ℝ) (k : Fin 3 → ℝ) : let J := even Sites - hopWave Sites μ k * even Sites * pair μ k
    turn (hopWave Sites μ k) (even Sites) * J = J * pair μ k ∧ Jᴴ * J = ((2 * (1 - (Real.cos μ * mean k) ^ 2) : ℝ) : ℂ) • 1 :=
  carries_of (hopWave_self μ k).1 (hopWave_self μ k).2 even_iso (even_mean μ k) (pair_unitary μ k) (pair_double μ k)

/-- **There are waves that stand still**: at each momentum one with the phase zero. -/
theorem idle (k : Fin 3 → ℝ) : ∃ v : Way → ℂ, v ≠ 0 ∧ ∀ a, ph k (flip a) * (grover *ᵥ v) (flip a) = v a := by
  let z (j : Fin 3) : ℂ := Complex.exp (Complex.I * k j)
  have p1 (j : Fin 3) : ph k (j, true) = z j := by simp [ph, z]
  have p2 (j : Fin 3) : ph k (j, false) = (z j)⁻¹ := by simp [ph, z, ← Complex.exp_neg]
  have z0 (j : Fin 3) : z j ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨p, q, npq, bal⟩ : ∃ p q : ℂ, (p ≠ 0 ∨ q ≠ 0) ∧ p * (1 - z 0) + q * (1 - z 1) = 0 := by
    by_cases h : z 0 = 1
    · exact ⟨1, 0, .inl one_ne_zero, by rw [h]; ring⟩
    · exact ⟨1 - z 1, -(1 - z 0), .inr (neg_ne_zero.2 (sub_ne_zero.2 (Ne.symm h))), by ring⟩
  let v : Way → ℂ := fun a => (![p, q, 0] : Fin 3 → ℂ) a.1 * if a.2 then 1 else -z a.1
  have sum : ∑ a, v a = 0 := by
    rw [Fintype.sum_prod_type]; simp [v, Fin.sum_univ_three]; linear_combination bal
  have g (a : Way) : (grover *ᵥ v) a = -v a := by
    have : (grover *ᵥ v) a = 1 / 3 * ∑ b, v b - v a := by
      simp only [Matrix.mulVec, dotProduct, grover, sub_mul, sum_sub_distrib, mul_sum]; simp
    rw [this, sum]; ring
  refine ⟨v, fun h => ?_, fun a => ?_⟩
  · have h0 := congrFun h (0, true)
    have h1 := congrFun h (1, true)
    simp [v] at h0 h1
    rcases npq with n | n <;> contradiction
  · rw [g]
    obtain ⟨j, b⟩ := a
    cases b
    · simp only [flip, Bool.not_false, p1, v]; simp; ring
    · simp only [flip, Bool.not_true, p2, v]; have := z0 j; simp; field_simp

/-- **A change of the phases leaves the sector.** The state `S s`, then a hop with the phase `θ` more on one axis. What comes is not a sum of the two states of the new sector. -/
theorem kick_leaves {θ κ : ℝ} (hθ : Complex.exp (Complex.I * θ) ≠ 1) (hκ : Complex.exp (Complex.I * κ) ≠ 1) :
    ¬∃ p q : ℂ, ∀ a : Way, ph ![θ, κ, 0] (flip a) * ph ![0, κ, 0] a = p + q * ph ![θ, κ, 0] (flip a) := by
  rintro ⟨p, q, h⟩
  have h2 := h (2, true)
  have h1 := h (1, false)
  have h0 := h (0, false)
  simp [ph, flip, ← Complex.exp_add] at h0 h1 h2
  have q0 : q = 0 := by
    have : q * (Complex.exp (Complex.I * κ) - 1) = 0 := by linear_combination h2 - h1
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hκ)
  rw [q0] at h0 h2
  exact hθ (by rw [h0]; linear_combination -h2)

end sector

/-! ## There is such a step -/

/-- The six hops with the unitary `grover`: go the way `a`, and hold the way back. -/
def sixPart (a : Way) : Matrix Way Way ℂ := fun b c => if b = flip a then grover a c else 0

/-- **A step of the kind that is forced exists, on six dimensions**, and it keeps the norm for all phases, also for the ones of `walk_loses`. -/
theorem six_runs : (∀ a b, a ≠ b → (sixPart a)ᴴ * sixPart b = 0) ∧ ∑ a, (sixPart a)ᴴ * sixPart a = 1 ∧ Keeps (hop sixHop) bent sixPart := by
  have o (a b : Way) (h : a ≠ b) : (sixPart a)ᴴ * sixPart b = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine sum_eq_zero fun c _ => ?_
    by_cases e : c = flip a
    · have : ¬flip a = flip b := fun g => h (by rw [← flip_flip a, g, flip_flip])
      simp [sixPart, e, this]
    · simp [conjTranspose_apply, sixPart, e]
  have u : ∑ a, (sixPart a)ᴴ * sixPart a = 1 := by
    have g := grover_square.1
    rw [← congrArg (· * grover) grover_square.2] at g
    rw [← g]
    ext i j
    rw [Matrix.sum_apply, Matrix.mul_apply]
    refine sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_apply, sum_eq_single (flip a) (fun c _ h => by simp [sixPart, h]) (by simp)]
    simp [sixPart, conjTranspose_apply]
  exact ⟨o, u, coin_keeps _ _ _ o u fun a x => (bent_link a x).2⟩

open scoped Classical in
/-- **And one with links.** A charge at `0` with an equal charge of the other sign at rest there, and empty links. The norm is one, the law of Gauss holds, and after one tick the charge is on each of the six next places, with one unit on the link that it went. -/
theorem joint_runs : let ψ : All Six Unit → ℂ := fun s => if s = ((0, 0), ((0, true), ())) then 1 else 0
    weight ψ = 1 ∧ (∀ s, ψ s ≠ 0 → ∀ y, WholeRate.out sixHop s.1.2 y = -(if y = 0 then 1 else 0) + if y = s.1.1 then 1 else 0) ∧
    ∀ a, joint sixHop (grover ⊗ₖ (1 : Matrix Unit Unit ℂ)) ψ ((hop sixHop a, writes sixHop a 0 0), (flip a, ())) = grover a (0, true) ∧ grover a (0, true) ≠ 0 := by
  intro ψ
  refine ⟨?_, fun s hs y => ?_, fun a => ⟨?_, ?_⟩⟩
  · unfold weight
    rw [tsum_eq_single ((0, 0), ((0, true), ())) fun s h => by simp [ψ, h]]
    simp [ψ]
  · have : s = ((0, 0), ((0, true), ())) := by by_contra h; exact hs (by simp [ψ, h])
    subst this; simp [WholeRate.out]
  · have e : swap sixHop (((hop sixHop a, writes sixHop a 0 0), (flip a, ())) : All Six Unit) = ((0, 0), (a, ())) := by
      have := swap_swap sixHop (((0, 0), (a, ())) : All Six Unit)
      rw [show swap sixHop (((0, 0), (a, ())) : All Six Unit) = ((hop sixHop a, writes sixHop a 0 0), (flip a, ())) by simp [swap]] at this
      exact this
    rw [joint, jointAt, e, coin]
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_eq_single ((0, true), ()) (fun c _ h => by simp [ψ, h]) (by simp)]
    simp [ψ, Matrix.kroneckerMap_apply]
  · unfold grover; split_ifs <;> norm_num

/-- The unitary that takes each way to its opposite. -/
def onward : Matrix Way Way ℂ := fun a b => if a = flip b then 1 else 0

/-- **Three steps that treat all axes alike, and keep norm and Gauss, but move in three ways.** With `1` the carrier goes to the next place and back, for ever. With `onward` it goes straight on, one hop for each tick. With `grover` it spreads with the cone of matter (`carries`). -/
theorem three_ways {X : Type*} [AddCommGroup X] [DecidableEq X] (d : Fin 3 → X) {I : Type*} [Fintype I] [DecidableEq I] (ψ : All X I → ℂ) :
    joint d 1 (joint d 1 ψ) = ψ ∧ (∀ s, joint d (onward ⊗ₖ (1 : Matrix I I ℂ)) ψ s = ψ ((s.1.1 + hop d s.2.1, writes d s.2.1 s.1.1 s.1.2), s.2)) ∧
    onwardᴴ * onward = 1 ∧ ∀ σ : Equiv.Perm Way, (∀ a, σ (flip a) = flip (σ a)) → ∀ a b, onward (σ a) (σ b) = onward a b := by
  refine ⟨?_, fun s => ?_, ?_, fun σ h a b => ?_⟩
  · have c (φ : All X I → ℂ) (s : All X I) : joint d 1 φ s = φ (swap d s) := by simp only [joint, jointAt, coin, one_mulVec]
    funext s; rw [c, c, swap_swap]
  · simp only [joint, jointAt, coin, swap, Matrix.mulVec, dotProduct]
    rw [sum_eq_single (s.2.1, s.2.2) (fun c _ h => ?_) (by simp)]
    · simp [onward, Matrix.kroneckerMap_apply]
    · have : ¬(flip s.2.1 = flip c.1 ∧ s.2.2 = c.2) := fun g => h (Prod.ext (by rw [← flip_flip c.1, ← g.1, flip_flip]) g.2.symm)
      simp only [onward, Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases e : flip s.2.1 = flip c.1
      · simp [show ¬s.2.2 = c.2 from fun g => this ⟨e, g⟩]
      · simp [e]
  · ext a b
    rw [Matrix.mul_apply, sum_eq_single (flip a) (fun c _ h => by simp [conjTranspose_apply, onward, h]) (by simp)]
    have : flip a = flip b ↔ a = b := ⟨fun g => by rw [← flip_flip a, g, flip_flip], fun g => by rw [g]⟩
    simp [conjTranspose_apply, onward, this, Matrix.one_apply]
  · simp only [onward, ← h, σ.injective.eq_iff]

/-! ## On `Spin` itself, one axis for each tick -/

/-- The parts of a step along the axis `j`. -/
def axisPart (j : Fin 3) (a : Way) : Spin := if a.1 = j then (2 : ℂ)⁻¹ • (1 + (if a.2 then (1 : ℂ) else -1) • alpha j) else 0

/-- **It keeps the norm for all phases.** -/
theorem axis_keeps {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] (d : Fin 3 → X) (θ : Way → X → ℂ) (u : ∀ a x, star (θ a x) * θ a x = 1) (j : Fin 3) : Keeps (hop d) θ (axisPart j) := by
  have h (j : Fin 3) : (alpha j)ᴴ = alpha j ∧ alpha j * alpha j = 1 := by
    constructor <;> ext a b <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [alpha, conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_four]
  have p (s t : Bool) : (axisPart j (j, s))ᴴ * axisPart j (j, t) = if s = t then axisPart j (j, t) else 0 := by
    cases s <;> cases t <;> simp [axisPart, (h j).1, mul_add, add_mul, (h j).2, smul_smul] <;> module
  refine coin_keeps _ _ _ (fun a b ab => ?_) ?_ u
  · obtain ⟨i, s⟩ := a; obtain ⟨l, t⟩ := b
    by_cases hi : i = j
    · by_cases hl : l = j
      · subst hi; subst hl
        rw [p]; simp only [ite_eq_right_iff]; intro e; exact absurd (by rw [e]) ab
      · simp [axisPart, hl]
    · simp [axisPart, hi]
  · rw [Fintype.sum_prod_type, sum_eq_single j (fun i _ hi => by simp [axisPart, hi]) (by simp)]
    simp only [p, ite_true, Fintype.sum_bool]
    simp only [axisPart, ite_true, Bool.false_eq_true, ite_false]
    module

end E8Action.JointStep
