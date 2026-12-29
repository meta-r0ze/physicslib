import HadronSubstrate.AxialCount

/-! # The spin and label factors of one pion crossing

Use the real Pauli basis X, iY, Z. Multiplying the middle matrix by
−i on both sides recovers Y. All matrix elements are projections onto
the four nucleon states. The operator may also reach other baryons. -/

namespace HadronTransfer.PionSpin
open HadronSubstrate.AxialCount

def pauli (a : Fin 3) (o i : ℕ) : ℤ :=
  if a = 2 then if o = i then if o = 0 then 1 else -1 else 0
  else if o = i then 0 else if a = 1 ∧ o = 1 then -1 else 1

def joint (a b : Fin 3) (o i : ℕ) : ℤ :=
  pauli a (o/2) (i/2) * pauli b (o%2) (i%2)

def down (v : Vec) := total (fun o i => if o = i+2 then 1 else 0) v

def state : Fin 4 → Vec := ![proton, neutron, down proton, down neutron]


/-- The two Pauli factors are signed permutations. Compute a column by
sending each nonzero coefficient to its unique output digit. -/
def image (a b : Fin 3) (i : ℕ) :=
  2 * (if a = 2 then i/2 else 1-i/2) + (if b = 2 then i%2 else 1-i%2)

theorem unique_output : ∀ a b : Fin 3, ∀ i o : Fin 4,
    joint a b o i ≠ 0 ↔ o.val = image a b i := by decide +kernel

/-- Sparse coefficients for kernel reduction. `states` checks the entire table against AxialCount. -/
def support (i : Fin 4) : List ℕ :=
  ![[3,6,9,12,18,24,33,36,48],[7,13,19,22,25,28,37,49,52],
    [11,14,26,35,38,41,44,50,56],[15,27,30,39,45,51,54,57,60]] i

def coeff (i : Fin 4) (j : ℕ) : ℤ :=
  if j ∈ support i then
    (if i = 0 ∨ i = 3 then 1 else -1) *
      (if j ∈ [3,12,48,22,25,37,26,38,41,15,51,60] then 4 else -2)
  else 0

set_option maxHeartbeats 2000000 in
theorem states : ∀ i : Fin 4,
    state i = (List.range 64).map (fun j => (coeff i j : ℚ)) ∧
    support i = (List.range 64).filter (fun j => coeff i j ≠ 0) ∧
    ((support i).map (fun j => (coeff i j)^2)).sum = 72 := by decide +kernel

def entry (a b : Fin 3) (i j : Fin 4) : ℤ :=
  ((support j).map fun x => coeff j x * ((List.range 3).map fun r =>
    let d := car x r
    let t := image a b d
    joint a b t d * coeff i (setc x r t)).sum).sum

set_option maxHeartbeats 4000000 in
theorem counts : ∀ a b : Fin 3, ∀ i j : Fin 4,
    entry a b i j = 120 * joint a b i j := by decide +kernel

theorem nine (a b : Fin 3) (i j : Fin 4) :
    (entry a b i j : ℚ) / 72 = (5/3 : ℚ) * joint a b i j := by
  rw [counts]; push_cast; ring

noncomputable section

/-- Diagonal matrix element of M ⊗ M in ↑↑ or in
(↑↓ ± ↓↑)/√2. Minus denotes the singlet, not a product ↑↓. -/
inductive Pair | aligned | even | odd

def readPair (p : Pair) (u v w t : ℂ) : ℂ :=
  match p with
  | .aligned => u*u
  | .even => (u*t + t*u + v*w + w*v)/2
  | .odd => (u*t + t*u - v*w - w*v)/2

/-- Assume a derivative pion coupling with common strength. The real
Pauli basis above has coefficients x, −iy, z. -/
def axis (x y z : ℝ) (o i : ℕ) : ℂ :=
  (x : ℂ)*pauli 0 o i - Complex.I*y*pauli 1 o i + (z : ℂ)*pauli 2 o i

theorem components (x y z : ℝ) :
    axis x y z 0 0 = z ∧ axis x y z 0 1 = x - Complex.I*y ∧
    axis x y z 1 0 = x + Complex.I*y ∧ axis x y z 1 1 = -z := by
  norm_num [axis,pauli]

def response (p : Pair) (x y z : ℝ) : ℝ :=
  (readPair p z (x - Complex.I*y) (x + Complex.I*y) (-z)).re

def label (p : Pair) (c h : ℝ) :=
  c * (response p 1 0 0 + response p 0 1 0) + h * response p 0 0 1

/-- c and h are the charged and neutral radial amplitudes per Cartesian
component. The two charged components together exchange p and n. -/
def factor (s l : Pair) (c h x y z : ℝ) :=
  response s x y z * label l c h

theorem directions {x y z : ℝ} (unit : x^2+y^2+z^2=1) (c h : ℝ) :
    factor .aligned .odd c h x y z = z^2*(-2*c-h) ∧
    factor .even .odd c h x y z = (1-2*z^2)*(-2*c-h) ∧
    factor .odd .even c h x y z = -2*c+h := by
  simp [factor, label, response, readPair]
  refine ⟨by ring, ?_, ?_⟩
  · linear_combination (-2*c-h)*unit
  · linear_combination (-2*c+h)*unit

/-- The six axial directions integrate all diagonal quadratic moments
exactly. Opposite directions have the same product. -/
def average (s l : Pair) (c h : ℝ) :=
  (factor s l c h 1 0 0 + factor s l c h 0 1 0 + factor s l c h 0 0 1)/3

theorem central (c h : ℝ) :
    average .aligned .odd c h = (-2*c-h)/3 ∧
    average .even .odd c h = (-2*c-h)/3 ∧
    average .odd .even c h = -2*c+h := by
  simp [average,factor,label,response,readPair]
  constructor
  · ring
  constructor <;> ring

/-- The charged matrix element in NucleonExchange.crossing already
includes both time orders. In the Pauli convention it equals 2c.
For the neutral pion each intermediate gap is −ω₀. -/
theorem orders {δ ω ω₀ v v₀ : ℝ} (gap : |δ| < ω) (positive : 0 < ω₀) :
    v^2 / (-ω-δ) + v^2 / (-ω+δ) = 2*(-v^2*ω/(ω^2-δ^2)) ∧
    v₀^2 / (-ω₀) + v₀^2 / (-ω₀) = -2*v₀^2/ω₀ := by
  obtain ⟨a,b⟩ := abs_lt.mp gap
  have l : -ω-δ ≠ 0 := by linarith
  have r : -ω+δ ≠ 0 := by linarith
  have d : ω^2-δ^2 ≠ 0 := by rw [show ω^2-δ^2=(-ω-δ)*(-ω+δ) by ring]; exact mul_ne_zero l r
  constructor <;> field_simp <;> ring

theorem split_iff (c h : ℝ) :
    average .aligned .odd c h = average .odd .even c h ↔ c = h := by
  rw [(central c h).1,(central c h).2.2]
  constructor <;> intro e <;> linarith

theorem all_three :
    average .aligned .odd 1 1 = -1 ∧ average .odd .even 1 1 = -1 ∧
    factor .aligned .odd 1 1 0 0 1 = -3 ∧ factor .even .odd 1 1 0 0 1 = 3 := by
  norm_num [average,factor,label,response,readPair]

end
end HadronTransfer.PionSpin
