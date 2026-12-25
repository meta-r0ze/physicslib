import E8Transitions.OwnRoute

/-!
# One tick for all axes

The reference update moves the carriers of two axes and leaves two axes idle. Is there an update that serves all four axes alike, and do the idle axes carry the two transverse waves of light?

**Three axes, not four.** A rule `R` gives each carrier a step in space, and it is the same after each half turn of space.
* `rest_stays`: a carrier on the axis of rest does not move, for any such rule.
* `own_axis`: a carrier on an axis of space moves along its own axis or not at all.
* `three_axes`: `R v = place of v` is such a rule. It serves the three axes of space alike (`OwnRoute.vector_own`). So **one idle axis is forced and the other one comes only from the choice of the reference.** The idle axis that is forced is the axis of rest: it moves in time.

**The idle axes are not light.** `no_transverse`: let the carriers of the vector class move along their own axes, and let them mix at each site in any way that is the same after a half turn about the direction of the wave. A pattern across the direction (odd under the half turn) then has the same update for each wavelength. **It does not travel.** So no update of single vector carriers has transverse waves along an axis, and a search for one can stop.

Light is a phase and a rate on each link along an axis (`E8Action.TickLight`), and it has two transverse waves in each direction.
-/

noncomputable section
open Matrix Finset
namespace E8Transitions.AllAxes
open E8Action.CarrierEvents

/-- The half turn of space about axis `i`. -/
def turn (i : Fin 3) (x : Fin 3 → ℤ) : Fin 3 → ℤ := fun j => if j = i then x j else -x j

/-- The same half turn on the four numbers of a carrier. The last one is the axis of rest. -/
def turn4 (i : Fin 3) (v : Fin 4 → ℤ) : Fin 4 → ℤ := ![turn i ![v 0, v 1, v 2] 0, turn i ![v 0, v 1, v 2] 1, turn i ![v 0, v 1, v 2] 2, v 3]

/-- The rule is the same after each half turn. -/
def Alike (R : (Fin 4 → ℤ) → Fin 3 → ℤ) : Prop := ∀ i v, R (turn4 i v) = turn i (R v)

/-- **A carrier on an axis of space keeps to it.** -/
theorem own_axis {R : (Fin 4 → ℤ) → Fin 3 → ℤ} (h : Alike R) (i : Fin 3) {v : Fin 4 → ℤ} (f : turn4 i v = v) {j : Fin 3} (hj : j ≠ i) : R v j = 0 := by
  have k := congrFun (h i v) j
  rw [f] at k
  simp only [turn, ite_eq_right hj] at k
  omega

/-- **The axis of rest does not move**, for any rule. -/
theorem rest_stays {R : (Fin 4 → ℤ) → Fin 3 → ℤ} (h : Alike R) {v : Fin 4 → ℤ} (h0 : v 0 = 0) (h1 : v 1 = 0) (h2 : v 2 = 0) : R v = 0 := by
  have f (i : Fin 3) : turn4 i v = v := by
    funext j
    fin_cases j <;> simp [turn4, turn, h0, h1, h2]
  funext j
  by_cases e : j = 0
  · exact own_axis h 1 (f 1) (by subst e; decide)
  · exact own_axis h 0 (f 0) e

theorem three_axes : Alike fun v => ![v 0, v 1, v 2] := by
  intro i v
  funext j
  fin_cases j <;> rfl

/-! ## Waves along an axis -/

/-- Each class of carriers is closed under the half turn. -/
theorem closed : ∀ c : Fin 3, ∀ i : Fin 3, ∀ v : Carrier c, ∃ w : Carrier c, vector w = turn4 i (vector v) := by decide +kernel

/-- One tick on a wave along axis 2 with the phase `k` for each unit: mix at the site, then each carrier goes its own way. -/
def tick {c : Fin 3} (C : Matrix (Carrier c) (Carrier c) ℂ) (k : ℝ) (ψ : Carrier c → ℂ) : Carrier c → ℂ :=
  fun v => Complex.exp (Complex.I * (k * (vector v 2 : ℝ) : ℝ)) * (C *ᵥ ψ) v

theorem off_axis : ∀ v : Carrier 0, turn4 2 (vector v) ≠ vector v → vector v 2 = 0 := by decide +kernel

/-- **No transverse wave of vector carriers.** The update of a pattern across the direction does not depend on the wavelength. `τ` is the half turn on the carriers. -/
theorem no_transverse (τ : Equiv.Perm (Carrier 0)) (hτ : ∀ v, vector (τ v) = turn4 2 (vector v)) (C : Matrix (Carrier 0) (Carrier 0) ℂ) (hC : ∀ v w, C (τ v) (τ w) = C v w)
    {ψ : Carrier 0 → ℂ} (odd : ∀ v, ψ (τ v) = -ψ v) (k : ℝ) : tick C k ψ = C *ᵥ ψ ∧ ∀ v, tick C k ψ (τ v) = -tick C k ψ v := by
  have o (v : Carrier 0) : (C *ᵥ ψ) (τ v) = -(C *ᵥ ψ) v := by
    simp only [mulVec, dotProduct]
    rw [← Equiv.sum_comp τ, ← sum_neg_distrib]
    exact sum_congr rfl fun w _ => by rw [hC, odd]; ring
  have e : tick C k ψ = C *ᵥ ψ := by
    funext v
    by_cases f : turn4 2 (vector v) = vector v
    · have t : τ v = v := vector_injective 0 ((hτ v).trans f)
      have z := o v
      rw [t] at z
      have : (C *ᵥ ψ) v = 0 := by linear_combination z / 2
      simp [tick, this]
    · simp [tick, off_axis v f]
  exact ⟨e, fun v => by rw [e, o]⟩

end E8Transitions.AllAxes
