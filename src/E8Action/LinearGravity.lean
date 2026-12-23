import E8Action.TimeSign
import Mathlib.Tactic

/-!
# Small ripples of the lattice obey Einstein's linear equations

A ripple is a symmetric array `h`. `p` is the vector of difference symbols. Relabelling the sites by
`ξ` changes `h` by `p_i ξ_j + p_j ξ_i`. **Premise: this costs nothing** (weakened in `CountedEvents`).

* `lattice_cost_eq`: every cost quadratic in `p` and in `h`, and unchanged by the lattice's axis
  permutations and flips, is a combination of nine. The list is proved complete, not assumed.
* `lattice_cost_unique`: with the premise one cost is left, up to its size: the linear Einstein one.
* `relabelling_invariant_iff`: the same ratio is forced for any signs of the metric.
* `quadraticVariation_eq`: varying that cost gives the linearized Einstein tensor, which is defined from
  the linearized Ricci tensor and not assumed.
* `off_null_relabelling`, `null_waves`: a source-free ripple that is not a relabelling is null, and there
  are exactly two of them. No gauge is assumed.
* `standing_ripple_iff`, `sign_of_ripples`: a standing ripple obeys the same mode equation as light, so
  persistence picks the same sign of time (`TimeSign`).

These hold for any four-direction lattice with this symmetry. What is not derived: that relabelling costs
nothing, and that the cost is quadratic and local. The D₄ stencil itself is not checked here.
-/

noncomputable section
namespace E8Action.LinearGravity
open Finset

/-- The four coordinate axes. -/
abbrev Axis := Fin 4

/-- A vector of difference symbols. -/
abbrev Vector := Axis → ℝ

/-- A ripple, with symmetric entries supplied separately. -/
abbrev Ripple := Axis → Axis → ℝ

/-- Symmetry of a ripple. -/
def Symmetric (h : Ripple) : Prop := ∀ i j, h i j = h j i

/-- The relabelling shift `p_i ξ_j + p_j ξ_i`. -/
def relabel (p ξ : Vector) (h : Ripple) : Ripple :=
  fun i j => h i j + p i * ξ j + p j * ξ i

/-- Unchanged by every relabelling of a symmetric ripple. -/
def InvariantCost (C : Vector → Ripple → ℝ) : Prop :=
  ∀ h : Ripple, Symmetric h → ∀ p ξ : Vector, C p (relabel p ξ h) = C p h

private theorem symmetric_reversed {h : Ripple} (hh : Symmetric h) :
    h 1 0 = h 0 1 ∧ h 2 0 = h 0 2 ∧ h 3 0 = h 0 3 ∧
      h 2 1 = h 1 2 ∧ h 3 1 = h 1 3 ∧ h 3 2 = h 2 3 :=
  ⟨hh 1 0, hh 2 0, hh 3 0, hh 2 1, hh 3 1, hh 3 2⟩

/-! ## The four contractions, for any signs of the metric -/

/-- `p²`, with metric signs `s`. -/
def pSq (s p : Vector) : ℝ := ∑ i, s i * p i ^ 2

/-- `h` contracted with itself. -/
def hSq (s : Vector) (h : Ripple) : ℝ := ∑ i, ∑ j, s i * s j * h i j ^ 2

/-- The trace of `h`. -/
def trace (s : Vector) (h : Ripple) : ℝ := ∑ i, s i * h i i

/-- `p` contracted with one index of `h`. -/
def pMul (s p : Vector) (h : Ripple) (i : Axis) : ℝ := ∑ j, s j * p j * h j i

/-- `p` contracted with both indices of `h`. -/
def pHp (s p : Vector) (h : Ripple) : ℝ := ∑ i, s i * p i * pMul s p h i

/-- The cost with coefficients `(a, b, c, d)`. -/
def cost (a b c d : ℝ) (s p : Vector) (h : Ripple) : ℝ :=
  a * (pSq s p * hSq s h) + b * ∑ i, s i * pMul s p h i ^ 2 +
    c * (trace s h * pHp s p h) + d * (pSq s p * trace s h ^ 2)

private theorem pMul_relabel (s p ξ : Vector) (h : Ripple) (i : Axis) :
    pMul s p (relabel p ξ h) i =
      pMul s p h i + pSq s p * ξ i + p i * ∑ j, s j * p j * ξ j := by
  simp only [pMul, relabel, pSq, Fin.sum_univ_four]; ring

private theorem trace_relabel (s p ξ : Vector) (h : Ripple) :
    trace s (relabel p ξ h) = trace s h + 2 * ∑ j, s j * p j * ξ j := by
  simp only [trace, relabel, Fin.sum_univ_four]; ring

/-- The Einstein cost is unchanged by relabelling, for any signs. -/
theorem einstein_cost_invariant (a : ℝ) (s : Vector) :
    InvariantCost (cost a (-2 * a) (2 * a) (-a) s) := by
  intro h hh p ξ
  have h2 : hSq s (relabel p ξ h) = hSq s h + 4 * ∑ i, s i * ξ i * pMul s p h i +
      2 * pSq s p * ∑ i, s i * ξ i ^ 2 + 2 * (∑ j, s j * p j * ξ j) ^ 2 := by
    obtain ⟨h10, h20, h30, h21, h31, h32⟩ := symmetric_reversed hh
    simp only [hSq, relabel, pMul, pSq, Fin.sum_univ_four, h10, h20, h30, h21, h31, h32]; ring
  have h3 : pHp s p (relabel p ξ h) = pHp s p h + 2 * pSq s p * ∑ j, s j * p j * ξ j := by
    simp only [pHp, pMul_relabel]
    simp only [pSq, Fin.sum_univ_four]; ring
  have h4 : ∑ i, s i * pMul s p (relabel p ξ h) i ^ 2 = ∑ i, s i * pMul s p h i ^ 2 +
      2 * pSq s p * ∑ i, s i * ξ i * pMul s p h i + 2 * pHp s p h * ∑ j, s j * p j * ξ j +
      pSq s p ^ 2 * ∑ i, s i * ξ i ^ 2 + 3 * pSq s p * (∑ j, s j * p j * ξ j) ^ 2 := by
    simp only [pMul_relabel, pHp]
    generalize pMul s p h = V
    simp only [pSq, Fin.sum_univ_four]; ring
  simp only [cost, h2, h3, h4, trace_relabel]
  ring

/-- **Relabelling forces the Einstein ratio `(1, -2, 2, -1)`**, whatever the signs of the metric. -/
theorem relabelling_invariant_iff {s : Vector} (hs : ∀ i, s i ≠ 0) (a b c d : ℝ) :
    InvariantCost (cost a b c d s) ↔ b = -2 * a ∧ c = 2 * a ∧ d = -a := by
  constructor
  · intro H
    have z : Symmetric fun _ _ => 0 := fun _ _ => rfl
    have e : Symmetric fun i j => if i = 1 ∧ j = 1 then 1 else 0 := fun i j => by
      simp only [and_comm]
    have h1 := H _ z (Pi.single 0 1) (Pi.single 1 1)
    have h2 := H _ z (Pi.single 0 1) (Pi.single 0 1)
    have h3 := H _ e (Pi.single 0 1) (Pi.single 0 1)
    simp [cost, pSq, hSq, trace, pMul, pHp, relabel, Fin.sum_univ_four, Pi.single_apply] at h1 h2 h3
    have s0 := hs 0
    have s1 := hs 1
    have e1 : s 0 ^ 2 * s 1 * (2 * a + b) = 0 := by linear_combination h1
    have e2 : s 0 ^ 3 * (a + b + c + d) = 0 := by linear_combination h2 / 4
    have e3 : s 0 ^ 2 * s 1 * (c + 2 * d) = 0 := by linear_combination h3 / 2 - 2 * e2
    have e1 := (mul_eq_zero.mp e1).resolve_left (by positivity)
    have e2 := (mul_eq_zero.mp e2).resolve_left (by positivity)
    have e3 := (mul_eq_zero.mp e3).resolve_left (by positivity)
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact einstein_cost_invariant a s

/-! ## The nine lattice costs -/

/-! Each keeps the axis symmetry: every axis occurs an even number of times. -/

def symCost0 (p : Vector) (h : Ripple) : ℝ := ∑ i, h i i ^ 2 * p i ^ 2
def symCost1 (p : Vector) (h : Ripple) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else h i i ^ 2 * p j ^ 2
def symCost2 (p : Vector) (h : Ripple) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else h i i * h i j * p i * p j
def symCost3 (p : Vector) (h : Ripple) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else h i i * h j j * p i ^ 2
def symCost4 (p : Vector) (h : Ripple) : ℝ :=
  ∑ i, ∑ j, ∑ k, if i = j ∨ i = k ∨ j = k then 0 else h i i * h j j * p k ^ 2
def symCost5 (p : Vector) (h : Ripple) : ℝ :=
  ∑ i, ∑ j, ∑ k, if i = j ∨ i = k ∨ j = k then 0 else h i i * h j k * p j * p k
def symCost6 (p : Vector) (h : Ripple) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else h i j ^ 2 * p i ^ 2
def symCost7 (p : Vector) (h : Ripple) : ℝ :=
  ∑ i, ∑ j, ∑ k, if i = j ∨ i = k ∨ j = k then 0 else h i j ^ 2 * p k ^ 2
def symCost8 (p : Vector) (h : Ripple) : ℝ :=
  ∑ i, ∑ j, ∑ k, if i = j ∨ i = k ∨ j = k then 0 else h i j * h i k * p j * p k
/-- A combination of the nine. -/
def symmetricCost (k : Fin 9 → ℝ) (p : Vector) (h : Ripple) : ℝ :=
  k 0 * symCost0 p h + k 1 * symCost1 p h + k 2 * symCost2 p h +
    k 3 * symCost3 p h + k 4 * symCost4 p h + k 5 * symCost5 p h +
    k 6 * symCost6 p h + k 7 * symCost7 p h + k 8 * symCost8 p h

/-! ## Every lattice cost is a combination of the nine -/

/-- Coefficients of a cost quadratic in `p` and in `h`. An entry of `h` is a pair of axes. -/
abbrev Coeff := Axis → Axis → Axis × Axis → Axis × Axis → ℝ

/-- The cost with given coefficients. -/
def poly (c : Coeff) (p : Vector) (x : Axis × Axis → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ a, ∑ b, c i j a b * (p i * p j * (x a * x b))

/-- A cost quadratic in the difference symbols and quadratic in the ripple. -/
def Biquadratic (C : Vector → Ripple → ℝ) : Prop :=
  ∃ c : Coeff, ∀ p h, Symmetric h → C p h = poly c p fun a => h a.1 a.2

/-- Unchanged by every permutation of the axes and every flip of their signs. -/
def LatticeSymmetric (C : Vector → Ripple → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm Axis) (e : Axis → ℝ), (∀ i, e i = 1 ∨ e i = -1) → ∀ p h, Symmetric h →
    C (fun i => e i * p (σ i)) (fun i j => e i * e j * h (σ i) (σ j)) = C p h

/-- The coefficients with both orders added, which is all a quadratic form sees. -/
private def both (c : Coeff) : Coeff := fun i j a b =>
  c i j a b + c i j b a + (c j i a b + c j i b a)

private theorem quad_unique {ι : Type*} [Fintype ι] [DecidableEq ι] {c d : ι → ι → ℝ}
    (h : ∀ x : ι → ℝ, ∑ a, ∑ b, c a b * (x a * x b) = ∑ a, ∑ b, d a b * (x a * x b)) (a b : ι) :
    c a b + c b a = d a b + d b a := by
  have ev (c : ι → ι → ℝ) (u v : ι) : ∑ a, ∑ b, c a b * (Pi.single (M := fun _ => ℝ) u 1 a *
      Pi.single (M := fun _ => ℝ) v 1 b) = c u v := by
    simp [Pi.single_apply]
  have pol (c : ι → ι → ℝ) : ∑ i, ∑ j, c i j *
      ((Pi.single (M := fun _ => ℝ) a 1 i + Pi.single (M := fun _ => ℝ) b 1 i) *
        (Pi.single (M := fun _ => ℝ) a 1 j + Pi.single (M := fun _ => ℝ) b 1 j)) =
      c a a + c a b + (c b a + c b b) := by
    rw [← ev c a a, ← ev c a b, ← ev c b a, ← ev c b b]
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have h1 := h fun i => Pi.single (M := fun _ => ℝ) a 1 i + Pi.single (M := fun _ => ℝ) b 1 i
  have h2 := h (Pi.single a 1)
  have h3 := h (Pi.single b 1)
  rw [pol, pol] at h1
  rw [ev, ev] at h2 h3
  linarith

/-- Two coefficient lists giving the same cost agree once both orders are added. -/
private theorem both_unique {c d : Coeff} (h : ∀ p x, poly c p x = poly d p x) : both c = both d := by
  have fact (c : Coeff) (p : Vector) (x : Axis × Axis → ℝ) :
      poly c p x = ∑ i, ∑ j, (∑ a, ∑ b, c i j a b * (x a * x b)) * (p i * p j) := by
    simp only [poly, sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by ring
  funext i j a b
  have h1 (x : Axis × Axis → ℝ) := quad_unique (c := fun i j => ∑ a, ∑ b, c i j a b * (x a * x b))
    (d := fun i j => ∑ a, ∑ b, d i j a b * (x a * x b))
    (fun p => (fact c p x).symm.trans ((h p x).trans (fact d p x))) i j
  have h2 := quad_unique (c := fun a b => c i j a b + c j i a b)
    (d := fun a b => d i j a b + d j i a b)
    (fun x => by simpa only [add_mul, sum_add_distrib] using h1 x) a b
  simp only [both]
  linarith

private theorem poly_both (c : Coeff) (p : Vector) (x : Axis × Axis → ℝ) :
    poly c p x = poly (both c) p x / 4 := by
  have h1 : poly (fun i j a b => c i j b a) p x = poly c p x :=
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have h2 (c : Coeff) : poly (fun i j a b => c j i a b) p x = poly c p x := by
    unfold poly
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by ring
  have h3 : poly (both c) p x = poly c p x + poly (fun i j a b => c i j b a) p x +
      (poly (fun i j a b => c j i a b) p x + poly (fun i j a b => c j i b a) p x) := by
    simp only [poly, both, add_mul, sum_add_distrib]
  have h4 : poly (fun i j a b => c j i b a) p x = poly c p x := (h2 fun i j a b => c i j b a).trans h1
  linarith [h2 c]

/-- An entry read in the other order. -/
private def turn (a : Axis × Axis) : Axis × Axis := (a.2, a.1)

private theorem poly_turn (c : Coeff) (p : Vector) (x : Axis × Axis → ℝ) :
    poly (fun i j a b => c i j (turn a) (turn b)) p x = poly c p fun a => x (turn a) := by
  unfold poly
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp (Equiv.prodComm Axis Axis)]
  refine sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp (Equiv.prodComm Axis Axis)]
  rfl

/-- What is left of a cost after its symmetries are used: a table of numbers. -/
private structure Table (T : Coeff) : Prop where
  swap_p : ∀ i j a b, T i j a b = T j i a b
  swap_h : ∀ i j a b, T i j a b = T i j b a
  turn_l : ∀ i j a b, T i j a b = T i j (turn a) b
  perm : ∀ (σ : Equiv.Perm Axis) i j k l m n, T (σ i) (σ j) (σ k, σ l) (σ m, σ n) = T i j (k, l) (m, n)
  flip : ∀ e : Axis → ℝ, (∀ i, e i = 1 ∨ e i = -1) → ∀ i j k l m n,
    e i * e j * (e k * e l) * (e m * e n) * T i j (k, l) (m, n) = T i j (k, l) (m, n)

/-- A lattice-symmetric quadratic cost has a table. -/
private theorem exists_table {C : Vector → Ripple → ℝ} (hC : Biquadratic C)
    (hL : LatticeSymmetric C) :
    ∃ T : Coeff, Table T ∧ ∀ p h, Symmetric h → C p h = poly T p (fun a => h a.1 a.2) / 4 := by
  obtain ⟨c, hc⟩ := hC
  -- the coefficients that read only the symmetric part of a ripple
  let d : Coeff := fun i j a b =>
    (c i j a b + c i j (turn a) b + (c i j a (turn b) + c i j (turn a) (turn b))) / 4
  let mid (x : Axis × Axis → ℝ) : Ripple := fun i j => (x (i, j) + x (j, i)) / 2
  have mid_symm (x) : Symmetric (mid x) := fun i j => by simp only [mid]; ring
  have re (f : Axis × Axis → ℝ) : ∑ a, f (turn a) = ∑ a, f a :=
    Equiv.sum_comp (Equiv.prodComm Axis Axis) f
  have hd (p x) : poly d p x = C p (mid x) := by
    rw [hc p _ (mid_symm x)]
    unfold poly
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have e1 : ∑ a, ∑ b, c i j (turn a) b * (p i * p j * (x a * x b)) =
        ∑ a, ∑ b, c i j a b * (p i * p j * (x (turn a) * x b)) :=
      re fun a => ∑ b, c i j a b * (p i * p j * (x (turn a) * x b))
    have e2 : ∑ a, ∑ b, c i j a (turn b) * (p i * p j * (x a * x b)) =
        ∑ a, ∑ b, c i j a b * (p i * p j * (x a * x (turn b))) :=
      sum_congr rfl fun a _ => re fun b => c i j a b * (p i * p j * (x a * x (turn b)))
    have e3 : ∑ a, ∑ b, c i j (turn a) (turn b) * (p i * p j * (x a * x b)) =
        ∑ a, ∑ b, c i j a b * (p i * p j * (x (turn a) * x (turn b))) := by
      rw [← re fun a => ∑ b, c i j a b * (p i * p j * (x (turn a) * x (turn b)))]
      exact sum_congr rfl fun a _ =>
        re fun b => c i j (turn a) b * (p i * p j * (x a * x (turn b)))
    calc _ = (∑ a, ∑ b, c i j a b * (p i * p j * (x a * x b)) +
          ∑ a, ∑ b, c i j (turn a) b * (p i * p j * (x a * x b)) +
          (∑ a, ∑ b, c i j a (turn b) * (p i * p j * (x a * x b)) +
          ∑ a, ∑ b, c i j (turn a) (turn b) * (p i * p j * (x a * x b)))) / 4 := by
            simp only [d, ← sum_add_distrib, sum_div]
            exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = _ := by
            rw [e1, e2, e3]
            simp only [← sum_add_distrib, sum_div]
            exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [mid, turn]; ring
  refine ⟨both d, ⟨fun i j a b => ?_, fun i j a b => ?_, fun i j a b => ?_, ?_, ?_⟩, ?_⟩
  · simp only [both]; ring
  · simp only [both]; ring
  · simp only [both, d, turn]; ring
  · intro σ i j k l m n
    let ρ : Axis × Axis ≃ Axis × Axis := σ.prodCongr σ
    have key : both (fun i j a b => d (σ i) (σ j) (ρ a) (ρ b)) = both d := by
      refine both_unique fun p x => ?_
      have s := hL σ⁻¹ (fun _ => 1) (fun _ => .inl rfl) p (mid x) (mid_symm x)
      rw [hd p x, ← s]
      simp only [one_mul]
      rw [show (fun i j => mid x (σ⁻¹ i) (σ⁻¹ j)) = mid (fun a => x (ρ.symm a)) from rfl]
      refine Eq.trans ?_ (hd (fun i => p (σ⁻¹ i)) fun a => x (ρ.symm a))
      symm
      unfold poly
      rw [← Equiv.sum_comp σ]
      refine sum_congr rfl fun i _ => ?_
      rw [← Equiv.sum_comp σ]
      refine sum_congr rfl fun j _ => ?_
      rw [← Equiv.sum_comp ρ]
      refine sum_congr rfl fun a _ => ?_
      rw [← Equiv.sum_comp ρ]
      refine sum_congr rfl fun b _ => ?_
      simp
    exact congrFun (congrFun (congrFun (congrFun key i) j) (k, l)) (m, n)
  · intro e he i j k l m n
    let w : Axis → Axis → Axis × Axis → Axis × Axis → ℝ := fun i j a b =>
      e i * e j * (e a.1 * e a.2) * (e b.1 * e b.2)
    have key : both (fun i j a b => w i j a b * d i j a b) = both d := by
      refine both_unique fun p x => ?_
      have s := hL 1 e he p (mid x) (mid_symm x)
      rw [hd p x, ← s]
      rw [show (fun i j => e i * e j * mid x ((1 : Equiv.Perm Axis) i) ((1 : Equiv.Perm Axis) j)) =
        mid (fun a => e a.1 * e a.2 * x a) by
          funext i j; simp only [mid, Equiv.Perm.one_apply]; ring]
      refine Eq.trans ?_ (hd (fun i => e i * p ((1 : Equiv.Perm Axis) i)) fun a => e a.1 * e a.2 * x a)
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
        sum_congr rfl fun _ _ => by simp only [w, Equiv.Perm.one_apply]; ring
    have := congrFun (congrFun (congrFun (congrFun key i) j) (k, l)) (m, n)
    simp only [both, w] at this ⊢
    linear_combination this
  · intro p h hh
    rw [← poly_both, hd]
    congr 1
    funext i j
    simp only [mid]
    rw [hh j i]; ring

private theorem Table.turn_r {T : Coeff} (hT : Table T) (i j : Axis) (a b : Axis × Axis) :
    T i j a b = T i j a (turn b) := by
  rw [hT.swap_h, hT.turn_l, hT.swap_h]

private theorem Table.odd {T : Coeff} (hT : Table T) (r i j k l m n : Axis)
    (h : (([i, j, k, l, m, n].count r) % 2 == 1) = true) : T i j (k, l) (m, n) = 0 := by
  have e := hT.flip (fun x => if x = r then -1 else 1)
    (fun x => by by_cases h : x = r <;> simp [h]) i j k l m n
  have s : ((if i = r then (-1 : ℝ) else 1) * (if j = r then -1 else 1) *
      ((if k = r then -1 else 1) * (if l = r then -1 else 1)) *
      ((if m = r then -1 else 1) * (if n = r then -1 else 1))) = -1 := by
    simp only [List.count_cons, List.count_nil, beq_iff_eq] at h
    by_cases h1 : i = r <;> by_cases h2 : j = r <;> by_cases h3 : k = r <;> by_cases h4 : l = r <;>
      by_cases h5 : m = r <;> by_cases h6 : n = r <;> simp [h1, h2, h3, h4, h5, h6] at h ⊢
  rw [s] at e
  linarith

/-- `odd`, with the axis found by evaluation. -/
private theorem Table.zero {T : Coeff} (hT : Table T) (i j k l m n : Axis)
    (h : ([0, 1, 2, 3].any fun r : Axis => ([i, j, k, l, m, n].count r) % 2 == 1) = true) :
    T i j (k, l) (m, n) = 0 := by
  obtain ⟨r, _, hr⟩ := List.any_eq_true.mp h
  exact hT.odd r i j k l m n hr

/-- The table seen along the first axis, on a symmetric ripple. -/
private theorem Table.along {T : Coeff} (hT : Table T) {h : Ripple} (hh : Symmetric h) :
    ∑ a : Axis × Axis, ∑ b : Axis × Axis, T 0 0 a b * (h a.1 a.2 * h b.1 b.2) =
      T 0 0 (0, 0) (0, 0) * h 0 0 ^ 2 +
      T 0 0 (1, 1) (1, 1) * (h 1 1 ^ 2 + h 2 2 ^ 2 + h 3 3 ^ 2) +
      2 * T 0 0 (0, 0) (1, 1) * (h 0 0 * (h 1 1 + h 2 2 + h 3 3)) +
      2 * T 0 0 (1, 1) (2, 2) * (h 1 1 * h 2 2 + h 1 1 * h 3 3 + h 2 2 * h 3 3) +
      4 * T 0 0 (0, 1) (0, 1) * (h 0 1 ^ 2 + h 0 2 ^ 2 + h 0 3 ^ 2) +
      4 * T 0 0 (1, 2) (1, 2) * (h 1 2 ^ 2 + h 1 3 ^ 2 + h 2 3 ^ 2) := by
  have z0022 : T 0 0 (0, 0) (2, 2) = T 0 0 (0, 0) (1, 1) :=
    (hT.perm (Equiv.swap 1 2) 0 0 0 0 1 1)
  have z0033 : T 0 0 (0, 0) (3, 3) = T 0 0 (0, 0) (1, 1) :=
    (hT.perm (Equiv.swap 1 3 * Equiv.swap 3 2) 0 0 0 0 1 1)
  have z0110 : T 0 0 (0, 1) (1, 0) = T 0 0 (0, 1) (0, 1) :=
    (hT.turn_r 0 0 (0, 1) (1, 0))
  have z0202 : T 0 0 (0, 2) (0, 2) = T 0 0 (0, 1) (0, 1) :=
    (hT.perm (Equiv.swap 1 2) 0 0 0 1 0 1)
  have z0220 : T 0 0 (0, 2) (2, 0) = T 0 0 (0, 1) (0, 1) :=
    ((hT.turn_r 0 0 (0, 2) (2, 0)).trans (hT.perm (Equiv.swap 1 2) 0 0 0 1 0 1))
  have z0303 : T 0 0 (0, 3) (0, 3) = T 0 0 (0, 1) (0, 1) :=
    (hT.perm (Equiv.swap 1 3 * Equiv.swap 3 2) 0 0 0 1 0 1)
  have z0330 : T 0 0 (0, 3) (3, 0) = T 0 0 (0, 1) (0, 1) :=
    ((hT.turn_r 0 0 (0, 3) (3, 0)).trans (hT.perm (Equiv.swap 1 3 * Equiv.swap 3 2) 0 0 0 1 0 1))
  have z1001 : T 0 0 (1, 0) (0, 1) = T 0 0 (0, 1) (0, 1) :=
    (hT.turn_l 0 0 (1, 0) (0, 1))
  have z1010 : T 0 0 (1, 0) (1, 0) = T 0 0 (0, 1) (0, 1) :=
    ((hT.turn_l 0 0 (1, 0) (1, 0)).trans (hT.turn_r 0 0 (0, 1) (1, 0)))
  have z1100 : T 0 0 (1, 1) (0, 0) = T 0 0 (0, 0) (1, 1) :=
    (hT.swap_h 0 0 (1, 1) (0, 0))
  have z1133 : T 0 0 (1, 1) (3, 3) = T 0 0 (1, 1) (2, 2) :=
    (hT.perm (Equiv.swap 2 3) 0 0 1 1 2 2)
  have z1221 : T 0 0 (1, 2) (2, 1) = T 0 0 (1, 2) (1, 2) :=
    (hT.turn_r 0 0 (1, 2) (2, 1))
  have z1313 : T 0 0 (1, 3) (1, 3) = T 0 0 (1, 2) (1, 2) :=
    (hT.perm (Equiv.swap 2 3) 0 0 1 2 1 2)
  have z1331 : T 0 0 (1, 3) (3, 1) = T 0 0 (1, 2) (1, 2) :=
    ((hT.turn_r 0 0 (1, 3) (3, 1)).trans (hT.perm (Equiv.swap 2 3) 0 0 1 2 1 2))
  have z2002 : T 0 0 (2, 0) (0, 2) = T 0 0 (0, 1) (0, 1) :=
    ((hT.turn_l 0 0 (2, 0) (0, 2)).trans (hT.perm (Equiv.swap 1 2) 0 0 0 1 0 1))
  have z2020 : T 0 0 (2, 0) (2, 0) = T 0 0 (0, 1) (0, 1) :=
    (((hT.turn_l 0 0 (2, 0) (2, 0)).trans (hT.turn_r 0 0 (0, 2) (2, 0))).trans (hT.perm (Equiv.swap 1 2) 0 0 0 1 0 1))
  have z2112 : T 0 0 (2, 1) (1, 2) = T 0 0 (1, 2) (1, 2) :=
    (hT.turn_l 0 0 (2, 1) (1, 2))
  have z2121 : T 0 0 (2, 1) (2, 1) = T 0 0 (1, 2) (1, 2) :=
    ((hT.turn_l 0 0 (2, 1) (2, 1)).trans (hT.turn_r 0 0 (1, 2) (2, 1)))
  have z2200 : T 0 0 (2, 2) (0, 0) = T 0 0 (0, 0) (1, 1) :=
    ((hT.swap_h 0 0 (2, 2) (0, 0)).trans (hT.perm (Equiv.swap 1 2) 0 0 0 0 1 1))
  have z2211 : T 0 0 (2, 2) (1, 1) = T 0 0 (1, 1) (2, 2) :=
    (hT.swap_h 0 0 (2, 2) (1, 1))
  have z2222 : T 0 0 (2, 2) (2, 2) = T 0 0 (1, 1) (1, 1) :=
    (hT.perm (Equiv.swap 1 2) 0 0 1 1 1 1)
  have z2233 : T 0 0 (2, 2) (3, 3) = T 0 0 (1, 1) (2, 2) :=
    (hT.perm (Equiv.swap 1 2 * Equiv.swap 2 3) 0 0 1 1 2 2)
  have z2323 : T 0 0 (2, 3) (2, 3) = T 0 0 (1, 2) (1, 2) :=
    (hT.perm (Equiv.swap 1 2 * Equiv.swap 2 3) 0 0 1 2 1 2)
  have z2332 : T 0 0 (2, 3) (3, 2) = T 0 0 (1, 2) (1, 2) :=
    ((hT.turn_r 0 0 (2, 3) (3, 2)).trans (hT.perm (Equiv.swap 1 2 * Equiv.swap 2 3) 0 0 1 2 1 2))
  have z3003 : T 0 0 (3, 0) (0, 3) = T 0 0 (0, 1) (0, 1) :=
    ((hT.turn_l 0 0 (3, 0) (0, 3)).trans (hT.perm (Equiv.swap 1 3 * Equiv.swap 3 2) 0 0 0 1 0 1))
  have z3030 : T 0 0 (3, 0) (3, 0) = T 0 0 (0, 1) (0, 1) :=
    (((hT.turn_l 0 0 (3, 0) (3, 0)).trans (hT.turn_r 0 0 (0, 3) (3, 0))).trans (hT.perm (Equiv.swap 1 3 * Equiv.swap 3 2) 0 0 0 1 0 1))
  have z3113 : T 0 0 (3, 1) (1, 3) = T 0 0 (1, 2) (1, 2) :=
    ((hT.turn_l 0 0 (3, 1) (1, 3)).trans (hT.perm (Equiv.swap 2 3) 0 0 1 2 1 2))
  have z3131 : T 0 0 (3, 1) (3, 1) = T 0 0 (1, 2) (1, 2) :=
    (((hT.turn_l 0 0 (3, 1) (3, 1)).trans (hT.turn_r 0 0 (1, 3) (3, 1))).trans (hT.perm (Equiv.swap 2 3) 0 0 1 2 1 2))
  have z3223 : T 0 0 (3, 2) (2, 3) = T 0 0 (1, 2) (1, 2) :=
    ((hT.turn_l 0 0 (3, 2) (2, 3)).trans (hT.perm (Equiv.swap 1 2 * Equiv.swap 2 3) 0 0 1 2 1 2))
  have z3232 : T 0 0 (3, 2) (3, 2) = T 0 0 (1, 2) (1, 2) :=
    (((hT.turn_l 0 0 (3, 2) (3, 2)).trans (hT.turn_r 0 0 (2, 3) (3, 2))).trans (hT.perm (Equiv.swap 1 2 * Equiv.swap 2 3) 0 0 1 2 1 2))
  have z3300 : T 0 0 (3, 3) (0, 0) = T 0 0 (0, 0) (1, 1) :=
    ((hT.swap_h 0 0 (3, 3) (0, 0)).trans (hT.perm (Equiv.swap 1 3 * Equiv.swap 3 2) 0 0 0 0 1 1))
  have z3311 : T 0 0 (3, 3) (1, 1) = T 0 0 (1, 1) (2, 2) :=
    ((hT.swap_h 0 0 (3, 3) (1, 1)).trans (hT.perm (Equiv.swap 2 3) 0 0 1 1 2 2))
  have z3322 : T 0 0 (3, 3) (2, 2) = T 0 0 (1, 1) (2, 2) :=
    ((hT.swap_h 0 0 (3, 3) (2, 2)).trans (hT.perm (Equiv.swap 1 2 * Equiv.swap 2 3) 0 0 1 1 2 2))
  have z3333 : T 0 0 (3, 3) (3, 3) = T 0 0 (1, 1) (1, 1) :=
    (hT.perm (Equiv.swap 1 3 * Equiv.swap 3 2) 0 0 1 1 1 1)
  simp only [Fintype.sum_prod_type, Fin.sum_univ_four]
  simp (discharger := decide) only [z0022, z0033, z0110, z0202, z0220, z0303, z0330, z1001, z1010, z1100, z1133, z1221, z1313, z1331, z2002, z2020, z2112, z2121, z2200, z2211, z2222, z2233, z2323, z2332, z3003, z3030, z3113, z3131, z3223, z3232, z3300, z3311, z3322, z3333, hT.zero]
  rw [hh 1 0, hh 2 0, hh 3 0, hh 2 1, hh 3 1, hh 3 2]
  ring

/-- The table seen along the first two axes at once. -/
private theorem Table.across {T : Coeff} (hT : Table T) {h : Ripple} (hh : Symmetric h) :
    ∑ a : Axis × Axis, ∑ b : Axis × Axis, T 0 1 a b * (h a.1 a.2 * h b.1 b.2) =
      4 * T 0 1 (0, 0) (0, 1) * ((h 0 0 + h 1 1) * h 0 1) +
      4 * T 0 1 (2, 2) (0, 1) * ((h 2 2 + h 3 3) * h 0 1) +
      8 * T 0 1 (2, 0) (2, 1) * (h 0 2 * h 1 2 + h 0 3 * h 1 3) := by
  have z0010 : T 0 1 (0, 0) (1, 0) = T 0 1 (0, 0) (0, 1) :=
    (hT.turn_r 0 1 (0, 0) (1, 0))
  have z0100 : T 0 1 (0, 1) (0, 0) = T 0 1 (0, 0) (0, 1) :=
    (hT.swap_h 0 1 (0, 1) (0, 0))
  have z0111 : T 0 1 (0, 1) (1, 1) = T 0 1 (0, 0) (0, 1) :=
    ((((hT.turn_l 0 1 (0, 1) (1, 1)).trans (hT.swap_h 0 1 (1, 0) (1, 1))).trans (hT.swap_p 0 1 (1, 1) (1, 0))).trans (hT.perm (Equiv.swap 0 1) 0 1 0 0 0 1))
  have z0122 : T 0 1 (0, 1) (2, 2) = T 0 1 (2, 2) (0, 1) :=
    (hT.swap_h 0 1 (0, 1) (2, 2))
  have z0133 : T 0 1 (0, 1) (3, 3) = T 0 1 (2, 2) (0, 1) :=
    ((hT.swap_h 0 1 (0, 1) (3, 3)).trans (hT.perm (Equiv.swap 2 3) 0 1 2 2 0 1))
  have z0212 : T 0 1 (0, 2) (1, 2) = T 0 1 (2, 0) (2, 1) :=
    ((hT.turn_l 0 1 (0, 2) (1, 2)).trans (hT.turn_r 0 1 (2, 0) (1, 2)))
  have z0221 : T 0 1 (0, 2) (2, 1) = T 0 1 (2, 0) (2, 1) :=
    (hT.turn_l 0 1 (0, 2) (2, 1))
  have z0313 : T 0 1 (0, 3) (1, 3) = T 0 1 (2, 0) (2, 1) :=
    (((hT.turn_l 0 1 (0, 3) (1, 3)).trans (hT.turn_r 0 1 (3, 0) (1, 3))).trans (hT.perm (Equiv.swap 2 3) 0 1 2 0 2 1))
  have z0331 : T 0 1 (0, 3) (3, 1) = T 0 1 (2, 0) (2, 1) :=
    ((hT.turn_l 0 1 (0, 3) (3, 1)).trans (hT.perm (Equiv.swap 2 3) 0 1 2 0 2 1))
  have z1000 : T 0 1 (1, 0) (0, 0) = T 0 1 (0, 0) (0, 1) :=
    ((hT.turn_l 0 1 (1, 0) (0, 0)).trans (hT.swap_h 0 1 (0, 1) (0, 0)))
  have z1011 : T 0 1 (1, 0) (1, 1) = T 0 1 (0, 0) (0, 1) :=
    (((hT.swap_h 0 1 (1, 0) (1, 1)).trans (hT.swap_p 0 1 (1, 1) (1, 0))).trans (hT.perm (Equiv.swap 0 1) 0 1 0 0 0 1))
  have z1022 : T 0 1 (1, 0) (2, 2) = T 0 1 (2, 2) (0, 1) :=
    ((hT.turn_l 0 1 (1, 0) (2, 2)).trans (hT.swap_h 0 1 (0, 1) (2, 2)))
  have z1033 : T 0 1 (1, 0) (3, 3) = T 0 1 (2, 2) (0, 1) :=
    (((hT.turn_l 0 1 (1, 0) (3, 3)).trans (hT.swap_h 0 1 (0, 1) (3, 3))).trans (hT.perm (Equiv.swap 2 3) 0 1 2 2 0 1))
  have z1101 : T 0 1 (1, 1) (0, 1) = T 0 1 (0, 0) (0, 1) :=
    (((hT.turn_r 0 1 (1, 1) (0, 1)).trans (hT.swap_p 0 1 (1, 1) (1, 0))).trans (hT.perm (Equiv.swap 0 1) 0 1 0 0 0 1))
  have z1110 : T 0 1 (1, 1) (1, 0) = T 0 1 (0, 0) (0, 1) :=
    ((hT.swap_p 0 1 (1, 1) (1, 0)).trans (hT.perm (Equiv.swap 0 1) 0 1 0 0 0 1))
  have z1202 : T 0 1 (1, 2) (0, 2) = T 0 1 (2, 0) (2, 1) :=
    (((hT.turn_l 0 1 (1, 2) (0, 2)).trans (hT.turn_r 0 1 (2, 1) (0, 2))).trans (hT.swap_h 0 1 (2, 1) (2, 0)))
  have z1220 : T 0 1 (1, 2) (2, 0) = T 0 1 (2, 0) (2, 1) :=
    ((hT.turn_l 0 1 (1, 2) (2, 0)).trans (hT.swap_h 0 1 (2, 1) (2, 0)))
  have z1303 : T 0 1 (1, 3) (0, 3) = T 0 1 (2, 0) (2, 1) :=
    ((((hT.turn_l 0 1 (1, 3) (0, 3)).trans (hT.turn_r 0 1 (3, 1) (0, 3))).trans (hT.swap_h 0 1 (3, 1) (3, 0))).trans (hT.perm (Equiv.swap 2 3) 0 1 2 0 2 1))
  have z1330 : T 0 1 (1, 3) (3, 0) = T 0 1 (2, 0) (2, 1) :=
    (((hT.turn_l 0 1 (1, 3) (3, 0)).trans (hT.swap_h 0 1 (3, 1) (3, 0))).trans (hT.perm (Equiv.swap 2 3) 0 1 2 0 2 1))
  have z2012 : T 0 1 (2, 0) (1, 2) = T 0 1 (2, 0) (2, 1) :=
    (hT.turn_r 0 1 (2, 0) (1, 2))
  have z2102 : T 0 1 (2, 1) (0, 2) = T 0 1 (2, 0) (2, 1) :=
    ((hT.turn_r 0 1 (2, 1) (0, 2)).trans (hT.swap_h 0 1 (2, 1) (2, 0)))
  have z2120 : T 0 1 (2, 1) (2, 0) = T 0 1 (2, 0) (2, 1) :=
    (hT.swap_h 0 1 (2, 1) (2, 0))
  have z2210 : T 0 1 (2, 2) (1, 0) = T 0 1 (2, 2) (0, 1) :=
    (hT.turn_r 0 1 (2, 2) (1, 0))
  have z3013 : T 0 1 (3, 0) (1, 3) = T 0 1 (2, 0) (2, 1) :=
    ((hT.turn_r 0 1 (3, 0) (1, 3)).trans (hT.perm (Equiv.swap 2 3) 0 1 2 0 2 1))
  have z3031 : T 0 1 (3, 0) (3, 1) = T 0 1 (2, 0) (2, 1) :=
    (hT.perm (Equiv.swap 2 3) 0 1 2 0 2 1)
  have z3103 : T 0 1 (3, 1) (0, 3) = T 0 1 (2, 0) (2, 1) :=
    (((hT.turn_r 0 1 (3, 1) (0, 3)).trans (hT.swap_h 0 1 (3, 1) (3, 0))).trans (hT.perm (Equiv.swap 2 3) 0 1 2 0 2 1))
  have z3130 : T 0 1 (3, 1) (3, 0) = T 0 1 (2, 0) (2, 1) :=
    ((hT.swap_h 0 1 (3, 1) (3, 0)).trans (hT.perm (Equiv.swap 2 3) 0 1 2 0 2 1))
  have z3301 : T 0 1 (3, 3) (0, 1) = T 0 1 (2, 2) (0, 1) :=
    (hT.perm (Equiv.swap 2 3) 0 1 2 2 0 1)
  have z3310 : T 0 1 (3, 3) (1, 0) = T 0 1 (2, 2) (0, 1) :=
    ((hT.turn_r 0 1 (3, 3) (1, 0)).trans (hT.perm (Equiv.swap 2 3) 0 1 2 2 0 1))
  simp only [Fintype.sum_prod_type, Fin.sum_univ_four]
  simp (discharger := decide) only [z0010, z0100, z0111, z0122, z0133, z0212, z0221, z0313, z0331, z1000, z1011, z1022, z1033, z1101, z1110, z1202, z1220, z1303, z1330, z2012, z2102, z2120, z2210, z3013, z3031, z3103, z3130, z3301, z3310, hT.zero]
  rw [hh 1 0, hh 2 0, hh 3 0, hh 2 1, hh 3 1, hh 3 2]
  ring

private theorem Table.shift {T : Coeff} (hT : Table T) (σ : Equiv.Perm Axis) (i j : Axis)
    (h : Ripple) :
    ∑ a : Axis × Axis, ∑ b : Axis × Axis, T (σ i) (σ j) a b * (h a.1 a.2 * h b.1 b.2) =
      ∑ a : Axis × Axis, ∑ b : Axis × Axis, T i j a b *
        (h (σ a.1) (σ a.2) * h (σ b.1) (σ b.2)) := by
  rw [← Equiv.sum_comp (σ.prodCongr σ)]
  refine sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp (σ.prodCongr σ)]
  exact sum_congr rfl fun b _ => by
    rw [← hT.perm σ i j a.1 a.2 b.1 b.2]; rfl

/-- **The nine costs are all of them.** -/
theorem lattice_cost_eq {C : Vector → Ripple → ℝ} (hC : Biquadratic C) (hL : LatticeSymmetric C) :
    ∃ k, ∀ p h, Symmetric h → C p h = symmetricCost k p h := by
  obtain ⟨T, hT, hTC⟩ := exists_table hC hL
  refine ⟨![T 0 0 (0, 0) (0, 0) / 4, T 0 0 (1, 1) (1, 1) / 4, 2 * T 0 1 (0, 0) (0, 1),
    T 0 0 (0, 0) (1, 1) / 2, T 0 0 (1, 1) (2, 2) / 4, T 0 1 (2, 2) (0, 1), T 0 0 (0, 1) (0, 1),
    T 0 0 (1, 2) (1, 2) / 2, 2 * T 0 1 (2, 0) (2, 1)], fun p h hh => ?_⟩
  rw [hTC p h hh]
  let S (i j : Axis) : ℝ := ∑ a : Axis × Axis, ∑ b : Axis × Axis, T i j a b * (h a.1 a.2 * h b.1 b.2)
  have fold : poly T p (fun a => h a.1 a.2) = ∑ i, ∑ j, p i * p j * S i j := by
    simp only [poly, S, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by ring
  have back (i j : Axis) : S i j = S j i :=
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [hT.swap_p]
  have at_ (σ : Equiv.Perm Axis) : Symmetric fun i j => h (σ i) (σ j) := fun i j => hh _ _
  have d0 := hT.along hh
  have d (i : Axis) := (hT.shift (Equiv.swap 0 i) 0 0 h).trans (hT.along (at_ _))
  have o (σ : Equiv.Perm Axis) := (hT.shift σ 0 1 h).trans (hT.across (at_ σ))
  have d1 := d 1
  have d2 := d 2
  have d3 := d 3
  have o01 := hT.across hh
  have o02 := o (Equiv.swap 1 2)
  have o03 := o (Equiv.swap 1 3)
  have o12 := o (Equiv.swap 0 1 * Equiv.swap 1 2)
  have o13 := o (Equiv.swap 0 1 * Equiv.swap 1 3)
  have o23 := o (Equiv.swap 0 2 * Equiv.swap 1 3)
  simp (decide := true) only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, ite_true, ite_false]
    at d1 d2 d3 o02 o03 o12 o13 o23
  obtain ⟨h10, h20, h30, h21, h31, h32⟩ := symmetric_reversed hh
  rw [fold]
  simp only [Fin.sum_univ_four, back 1 0, back 2 0, back 3 0, back 2 1, back 3 1, back 3 2]
  simp only [S, d0, d1, d2, d3, o01, o02, o03, o12, o13, o23]
  simp (decide := true) [symmetricCost, symCost0, symCost1, symCost2, symCost3, symCost4, symCost5,
    symCost6, symCost7, symCost8, Fin.sum_univ_four, h10, h20, h30, h21, h31, h32]
  ring

/-- Relabelling leaves one direction among the nine. -/
theorem nine_ratio {k : Fin 9 → ℝ} (H : InvariantCost (symmetricCost k)) :
    k 0 = 0 ∧ k 1 = 0 ∧ k 2 = 0 ∧ k 3 = 0 ∧
      k 5 = -2 * k 4 ∧ k 6 = 0 ∧ k 7 = -k 4 ∧ k 8 = 2 * k 4 := by
  have z : Symmetric fun _ _ => 0 := fun _ _ => rfl
  have d : Symmetric fun i j => if i = 0 ∧ j = 0 then 1 else 0 := fun i j => by simp only [and_comm]
  have o : Symmetric fun i j => if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0 := fun i j => by
    fin_cases i <;> fin_cases j <;> simp
  have w1 := H _ z ![0, 0, 0, 1] ![0, 0, 1, 0]
  have w2 := H _ d ![1, 0, 0, 1] ![-1, 0, 0, 0]
  have w3 := H _ z ![0, 0, 0, 1] ![0, 0, 0, 1]
  have w4 := H _ d ![0, 0, 0, 1] ![0, 0, 0, -1]
  have w5 := H _ o ![0, 1, 1, 1] ![-1, 0, 0, 0]
  have w6 := H _ o ![1, 1, 0, 0] ![-1, 0, 0, 0]
  have w7 := H _ d ![0, 0, 1, 1] ![0, 0, -1, 0]
  have w8 := H _ o ![1, 1, 0, 1] ![0, 0, 0, -1]
  simp (decide := true) [symmetricCost, symCost0, symCost1, symCost2, symCost3, symCost4, symCost5,
    symCost6, symCost7, symCost8, relabel, Fin.sum_univ_four] at w1 w2 w3 w4 w5 w6 w7 w8
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **One cost is left.** A cost that is quadratic in the differences and in the ripple, keeps the
lattice's symmetry and ignores relabelling is the Einstein cost, up to its size. -/
theorem lattice_cost_unique {C : Vector → Ripple → ℝ} (hC : Biquadratic C) (hL : LatticeSymmetric C)
    (hR : InvariantCost C) :
    ∃ a, ∀ p h, Symmetric h → C p h = cost a (-2 * a) (2 * a) (-a) (fun _ => 1) p h := by
  obtain ⟨k, hk⟩ := lattice_cost_eq hC hL
  have H : InvariantCost (symmetricCost k) := fun h hh p ξ => by
    have hr : Symmetric (relabel p ξ h) := fun i j => by simp only [relabel]; rw [hh i j]; ring
    rw [← hk p _ hr, ← hk p h hh]; exact hR h hh p ξ
  obtain ⟨h0, h1, h2, h3, h5, h6, h7, h8⟩ := nine_ratio H
  refine ⟨-k 4, fun p h hh => ?_⟩
  obtain ⟨h10, h20, h30, h21, h31, h32⟩ := symmetric_reversed hh
  rw [hk p h hh]
  simp (decide := true) [symmetricCost, h0, h1, h2, h3, h5, h6, h7, h8, symCost4, symCost5, symCost7,
    symCost8, cost, pSq, hSq, trace, pMul, pHp, Fin.sum_univ_four, h10, h20, h30, h21, h31, h32]
  ring

/-! ## The linearized Einstein tensor -/

/-- The linearized Ricci tensor. `H μ ν i j` is the second difference `∂_μ ∂_ν h_ij`. -/
def ricci (s : Vector) (H : Axis → Axis → Ripple) (i j : Axis) : ℝ :=
  (∑ k, s k * (H i k k j + H j k k i - H i j k k - H k k i j)) / 2

/-- The second differences of a ripple with symbols `p`. -/
def second (p : Vector) (h : Ripple) : Axis → Axis → Ripple := fun μ ν i j => p μ * p ν * h i j

/-- The linearized Einstein tensor. -/
def einstein (s : Vector) (H : Axis → Axis → Ripple) (i j : Axis) : ℝ :=
  ricci s H i j - if i = j then s i * (∑ k, s k * ricci s H k k) / 2 else 0

private theorem ricci_second (s p : Vector) (h : Ripple) (i j : Axis) :
    ricci s (second p h) i j =
      (p i * pMul s p h j + p j * pMul s p h i - p i * p j * trace s h - pSq s p * h i j) / 2 := by
  simp only [ricci, second, pMul, trace, pSq, Fin.sum_univ_four]; ring

/-- Two symmetric arrays paired by the metric. -/
def pair (s : Vector) (h g : Ripple) : ℝ := ∑ i, ∑ j, s i * s j * h i j * g i j

/-- **Varying the Einstein cost gives the Einstein tensor.** -/
theorem quadraticVariation_eq {s : Vector} (hs : ∀ i, s i ^ 2 = 1) (p : Vector) {h η : Ripple}
    (hη : Symmetric η) :
    cost 1 (-2) 2 (-1) s p (fun i j => h i j + η i j) - cost 1 (-2) 2 (-1) s p h -
        cost 1 (-2) 2 (-1) s p η =
      -4 * pair s η (einstein s (second p h)) := by
  have split : pair s η (einstein s (second p h)) = pair s η (ricci s (second p h)) -
      (∑ k, s k * ricci s (second p h) k k) / 2 * trace s η := by
    have cube (i : Axis) : s i * s i * s i = s i := by linear_combination s i * hs i
    simp (decide := true) only [pair, einstein, trace, Fin.sum_univ_four, ite_true, ite_false, sub_zero]
    generalize ricci s (second p h) = R
    linear_combination (-(s 0 * R 0 0 + s 1 * R 1 1 + s 2 * R 2 2 + s 3 * R 3 3) / 2) *
      (η 0 0 * cube 0 + η 1 1 * cube 1 + η 2 2 * cube 2 + η 3 3 * cube 3)
  have tr : ∑ k, s k * ricci s (second p h) k k = pHp s p h - pSq s p * trace s h := by
    simp only [ricci_second, pHp]
    generalize pMul s p h = V
    simp only [pSq, trace, Fin.sum_univ_four]; ring
  have pr : pair s η (ricci s (second p h)) =
      ∑ i, s i * pMul s p h i * pMul s p η i - (trace s h * pHp s p η + pSq s p * pair s η h) / 2 := by
    obtain ⟨e10, e20, e30, e21, e31, e32⟩ := symmetric_reversed hη
    simp only [pair, ricci_second]
    generalize pMul s p h = V
    generalize pSq s p = q
    generalize trace s h = t
    simp only [pHp, pMul, Fin.sum_univ_four, e10, e20, e30, e21, e31, e32]; ring
  have a1 (i : Axis) : pMul s p (fun i j => h i j + η i j) i = pMul s p h i + pMul s p η i := by
    simp only [pMul, Fin.sum_univ_four]; ring
  have a2 : trace s (fun i j => h i j + η i j) = trace s h + trace s η := by
    simp only [trace, Fin.sum_univ_four]; ring
  have a3 : pHp s p (fun i j => h i j + η i j) = pHp s p h + pHp s p η := by
    simp only [pHp, a1, Fin.sum_univ_four]; ring
  have a4 : hSq s (fun i j => h i j + η i j) = hSq s h + hSq s η + 2 * pair s η h := by
    simp only [hSq, pair, Fin.sum_univ_four]; ring
  have a5 : ∑ i, s i * pMul s p (fun i j => h i j + η i j) i ^ 2 = ∑ i, s i * pMul s p h i ^ 2 +
      ∑ i, s i * pMul s p η i ^ 2 + 2 * ∑ i, s i * pMul s p h i * pMul s p η i := by
    simp only [a1, Fin.sum_univ_four]; ring
  rw [split, tr, pr]
  simp only [cost, a2, a3, a4, a5]
  ring

/-! ## Every source-free ripple -/

/-- No source: the linearized Einstein tensor is zero. -/
def SourceFree (s : Vector) (H : Axis → Axis → Ripple) : Prop := ∀ i j, einstein s H i j = 0

/-- Without a source the Ricci tensor is zero too. -/
theorem sourceFree_iff {s : Vector} (hs : ∀ i, s i ^ 2 = 1) (H : Axis → Axis → Ripple) :
    SourceFree s H ↔ ∀ i j, ricci s H i j = 0 := by
  constructor
  · intro h
    have t : ∑ k, s k * ricci s H k k = 0 := by
      have e : ∑ k, s k * einstein s H k k = -∑ k, s k * ricci s H k k := by
        simp only [einstein, ite_true]
        generalize hR : ∑ k, s k * ricci s H k k = R
        simp only [Fin.sum_univ_four] at hR ⊢
        linear_combination hR - R / 2 * (hs 0 + hs 1 + hs 2 + hs 3)
      simp only [h _ _, mul_zero, sum_const_zero] at e
      linarith
    intro i j
    have := h i j
    simpa [einstein, t] using this
  · intro h i j
    simp [einstein, h]

/-- A relabelling has no source. -/
theorem relabelling_sourceFree {s : Vector} (hs : ∀ i, s i ^ 2 = 1) (p ξ : Vector) :
    SourceFree s (second p (relabel p ξ fun _ _ => 0)) := by
  rw [sourceFree_iff hs]
  intro i j
  rw [ricci_second, pMul_relabel, pMul_relabel, trace_relabel]
  simp only [relabel, pMul, trace, mul_zero, sum_const_zero]
  ring

/-- **Off the light cone nothing travels**: every source-free ripple is a relabelling. -/
theorem off_null_relabelling {s : Vector} (hs : ∀ i, s i ^ 2 = 1) {p : Vector} (hp : pSq s p ≠ 0)
    {h : Ripple} (H : SourceFree s (second p h)) : ∃ ξ, h = relabel p ξ fun _ _ => 0 := by
  rw [sourceFree_iff hs] at H
  refine ⟨fun j => (pMul s p h j - p j * trace s h / 2) / pSq s p, ?_⟩
  funext i j
  have e := H i j
  rw [ricci_second] at e
  simp only [relabel]
  field_simp
  linear_combination -4 * e

/-- One time direction and three of space. -/
def signs (σ : ℝ) : Vector := ![σ, 1, 1, 1]

private theorem signs_sq {σ : ℝ} (h : σ = 1 ∨ σ = -1) (i : Axis) : signs σ i ^ 2 = 1 := by
  rcases h with rfl | rfl <;> fin_cases i <;> simp [signs]

/-- Two unit directions of space across `p`. -/
private structure Across (p u v : Vector) : Prop where
  u0 : u 0 = 0
  v0 : v 0 = 0
  pu : p 1 * u 1 + p 2 * u 2 + p 3 * u 3 = 0
  pv : p 1 * v 1 + p 2 * v 2 + p 3 * v 3 = 0
  uu : u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 1
  vv : v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 1
  uv : u 1 * v 1 + u 2 * v 2 + u 3 * v 3 = 0
  /-- A direction of space across `p` is a combination of the two. -/
  span : ∀ w : Vector, w 0 = 0 → p 1 * w 1 + p 2 * w 2 + p 3 * w 3 = 0 → ∀ i,
    w i = u i * (u 1 * w 1 + u 2 * w 2 + u 3 * w 3) + v i * (v 1 * w 1 + v 2 * w 2 + v 3 * w 3)

private theorem exists_across {p : Vector} (h0 : p 0 ≠ 0)
    (hn : p 0 ^ 2 = p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) : ∃ u v, Across p u v := by
  by_cases hq : p 1 ^ 2 + p 2 ^ 2 = 0
  · have p1 : p 1 = 0 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
    have p2 : p 2 = 0 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
    have p3 : p 3 ≠ 0 := fun e => h0 (by simpa [p1, p2, e] using hn)
    refine ⟨![0, 1, 0, 0], ![0, 0, 1, 0], ⟨by simp, by simp, by simp [p1], by simp [p2], by simp,
      by simp, by simp, fun w w0 hw i => ?_⟩⟩
    have w3 : w 3 = 0 := by simpa [p1, p2, p3] using hw
    fin_cases i <;> simp [w0, w3]
  · set r := √(p 1 ^ 2 + p 2 ^ 2) with hr
    have r2 : r ^ 2 = p 1 ^ 2 + p 2 ^ 2 := Real.sq_sqrt (by positivity)
    have r0 : r ≠ 0 := fun e => hq (by rw [← r2, e]; ring)
    refine ⟨![0, -p 2 / r, p 1 / r, 0], ![0, -(p 3 * p 1) / (r * p 0), -(p 3 * p 2) / (r * p 0), r / p 0],
      ⟨by simp, by simp, ?_, ?_, ?_, ?_, ?_, fun w w0 hw i => ?_⟩⟩
    · simp; ring
    · simp; field_simp; linear_combination p 3 * r2
    · simp; field_simp; linear_combination -r2
    · simp; field_simp; linear_combination (r ^ 2 - p 3 ^ 2) * r2 - r ^ 2 * hn
    · simp; field_simp; ring
    · fin_cases i
      · simp [w0]
      · simp; field_simp
        linear_combination (r ^ 2 * p 1) * hw + (w 1 * p 0 ^ 2 - w 1 * p 1 ^ 2 - p 1 * p 2 * w 2) * r2 +
          (w 1 * p 1 ^ 2 + p 1 * p 2 * w 2) * hn
      · simp; field_simp
        linear_combination (r ^ 2 * p 2) * hw + (w 2 * p 0 ^ 2 - w 2 * p 2 ^ 2 - p 1 * p 2 * w 1) * r2 +
          (w 2 * p 2 ^ 2 + p 1 * p 2 * w 1) * hn
      · simp; field_simp
        linear_combination p 3 * hw + w 3 * hn - w 3 * r2

/-- A ripple of space only, across `p`, that keeps volume. -/
structure Transverse (p : Vector) (e : Ripple) : Prop where
  symm : Symmetric e
  time : ∀ i, e 0 i = 0
  across : ∀ i, p 1 * e 1 i + p 2 * e 2 i + p 3 * e 3 i = 0
  volume : e 1 1 + e 2 2 + e 3 3 = 0

/-- On a transverse ripple the Ricci tensor is the wave operator. -/
theorem transverse_ricci (σ : ℝ) {p : Vector} {e : Ripple} (he : Transverse p e) (i j : Axis) :
    ricci (signs σ) (second p e) i j = -(σ * p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) / 2 * e i j := by
  have v (i) : pMul (signs σ) p e i = 0 := by
    simp [pMul, signs, Fin.sum_univ_four, he.time i]
    linear_combination he.across i
  have t : trace (signs σ) e = 0 := by
    simp [trace, signs, Fin.sum_univ_four, he.time 0]
    linear_combination he.volume
  rw [ricci_second, v, v, t]
  simp [pSq, signs, Fin.sum_univ_four]
  ring

private theorem ricci_relabel (s p ξ : Vector) (h : Ripple) (i j : Axis) :
    ricci s (second p (relabel p ξ h)) i j = ricci s (second p h) i j := by
  rw [ricci_second, ricci_second, pMul_relabel, pMul_relabel, trace_relabel]
  simp only [relabel]
  ring

/-- A source-free null ripple is transverse once it is relabelled. -/
private theorem null_transverse {p : Vector} (h0 : p 0 ≠ 0) (hn : pSq (signs (-1)) p = 0)
    {h : Ripple} (hh : Symmetric h) (H : SourceFree (signs (-1)) (second p h)) :
    ∃ g ξ, Transverse p g ∧ h = relabel p ξ g := by
  rw [sourceFree_iff (signs_sq (.inr rfl))] at H
  let ξ : Vector := fun j => (h 0 j - p j * (h 0 0 / (2 * p 0))) / p 0
  have ξ0 : ξ 0 = h 0 0 / (2 * p 0) := by simp only [ξ]; field_simp; ring
  let g : Ripple := fun i j => h i j - p i * ξ j - p j * ξ i
  have hg : h = relabel p ξ g := by funext i j; simp only [relabel, g]; ring
  have gs : Symmetric g := fun i j => by simp only [g]; rw [hh i j]; ring
  have g0 (i) : g 0 i = 0 := by
    simp only [g, ξ0]
    simp only [ξ]
    field_simp
    ring
  have G (i j) : p i * pMul (signs (-1)) p g j + p j * pMul (signs (-1)) p g i -
      p i * p j * trace (signs (-1)) g = 0 := by
    have := H i j
    rw [hg, ricci_relabel, ricci_second, hn] at this
    linarith
  have v (i) : pMul (signs (-1)) p g i = p 1 * g 1 i + p 2 * g 2 i + p 3 * g 3 i := by
    simp [pMul, signs, Fin.sum_univ_four, g0 i]
  have v0 : pMul (signs (-1)) p g 0 = 0 := by
    rw [v, gs 1 0, gs 2 0, gs 3 0, g0, g0, g0]; ring
  have t0 : trace (signs (-1)) g = 0 := by
    have := G 0 0
    rw [v0] at this
    have : p 0 ^ 2 * trace (signs (-1)) g = 0 := by linear_combination -this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 h0)
  refine ⟨g, ξ, ⟨gs, g0, fun i => ?_, ?_⟩, hg⟩
  · have := G 0 i
    rw [v0, t0] at this
    have : p 0 * pMul (signs (-1)) p g i = 0 := by linear_combination this
    rw [← v]
    exact (mul_eq_zero.mp this).resolve_left h0
  · simp [trace, signs, Fin.sum_univ_four, g0 0] at t0
    linear_combination t0

/-- **On the light cone there are exactly two waves.** Every source-free ripple is one combination of two
fixed ripples, up to relabelling, and the combination is unique. -/
theorem null_waves {p : Vector} (hp : p ≠ 0) (hn : pSq (signs (-1)) p = 0) :
    ∃ e₁ e₂ : Ripple, Transverse p e₁ ∧ Transverse p e₂ ∧
      SourceFree (signs (-1)) (second p e₁) ∧ SourceFree (signs (-1)) (second p e₂) ∧
      ∀ h, Symmetric h → SourceFree (signs (-1)) (second p h) →
        ∃! c : ℝ × ℝ, ∃ ξ, h = relabel p ξ fun i j => c.1 * e₁ i j + c.2 * e₂ i j := by
  have n : p 0 ^ 2 = p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by
    simp [pSq, signs, Fin.sum_univ_four] at hn
    linarith
  have h0 : p 0 ≠ 0 := by
    intro e
    rw [e] at n
    apply hp
    funext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
  obtain ⟨u, v, f⟩ := exists_across h0 n
  have T1 : Transverse p fun i j => u i * u j - v i * v j :=
    ⟨fun i j => by ring, fun i => by rw [f.u0, f.v0]; ring,
      fun i => by linear_combination u i * f.pu - v i * f.pv, by linear_combination f.uu - f.vv⟩
  have T2 : Transverse p fun i j => u i * v j + v i * u j :=
    ⟨fun i j => by ring, fun i => by rw [f.u0, f.v0]; ring,
      fun i => by linear_combination v i * f.pu + u i * f.pv, by linear_combination 2 * f.uv⟩
  have free {e : Ripple} (he : Transverse p e) : SourceFree (signs (-1)) (second p e) := by
    rw [sourceFree_iff (signs_sq (.inr rfl))]
    intro i j
    rw [transverse_ricci (-1) he]
    linear_combination (e i j / 2) * n
  refine ⟨_, _, T1, T2, free T1, free T2, fun h hh H => ?_⟩
  obtain ⟨g, ξ, hg, rfl⟩ := null_transverse h0 hn hh H
  let U (j : Axis) := u 1 * g 1 j + u 2 * g 2 j + u 3 * g 3 j
  let V (j : Axis) := v 1 * g 1 j + v 2 * g 2 j + v 3 * g 3 j
  have col (i j) : g i j = u i * U j + v i * V j :=
    f.span (fun i => g i j) (hg.time j) (hg.across j) i
  have side (w : Vector) (j : Axis) : w 1 * g 1 j + w 2 * g 2 j + w 3 * g 3 j =
      u j * (u 1 * (w 1 * g 1 1 + w 2 * g 2 1 + w 3 * g 3 1) +
        u 2 * (w 1 * g 1 2 + w 2 * g 2 2 + w 3 * g 3 2) +
        u 3 * (w 1 * g 1 3 + w 2 * g 2 3 + w 3 * g 3 3)) +
      v j * (v 1 * (w 1 * g 1 1 + w 2 * g 2 1 + w 3 * g 3 1) +
        v 2 * (w 1 * g 1 2 + w 2 * g 2 2 + w 3 * g 3 2) +
        v 3 * (w 1 * g 1 3 + w 2 * g 2 3 + w 3 * g 3 3)) := by
    refine f.span (fun j => w 1 * g 1 j + w 2 * g 2 j + w 3 * g 3 j) ?_ ?_ j
    · simp only [hg.symm _ 0, hg.time]; ring
    · have a1 := hg.across 1
      have a2 := hg.across 2
      have a3 := hg.across 3
      rw [hg.symm 2 1, hg.symm 3 1] at a1
      rw [hg.symm 3 2] at a2
      simp only [hg.symm 2 1, hg.symm 3 1, hg.symm 3 2]
      linear_combination w 1 * a1 + w 2 * a2 + w 3 * a3
  let a := u 1 * U 1 + u 2 * U 2 + u 3 * U 3
  let b := v 1 * U 1 + v 2 * U 2 + v 3 * U 3
  let c := v 1 * V 1 + v 2 * V 2 + v 3 * V 3
  have hU (j) : U j = u j * a + v j * b := side u j
  have hb : u 1 * V 1 + u 2 * V 2 + u 3 * V 3 = b := by
    simp only [V, b, U, hg.symm 2 1, hg.symm 3 1, hg.symm 3 2]; ring
  have hV (j) : V j = u j * b + v j * c := by rw [← hb]; exact side v j
  have form (i j) : g i j = u i * (u j * a + v j * b) + v i * (u j * b + v j * c) := by
    rw [col i j, hU, hV]
  have ac : c = -a := by
    have t := hg.volume
    rw [form 1 1, form 2 2, form 3 3] at t
    linear_combination t - a * f.uu - c * f.vv - 2 * b * f.uv
  refine ⟨(a, b), ⟨ξ, ?_⟩, ?_⟩
  · congr 1
    funext i j
    rw [form i j, ac]; ring
  · rintro ⟨a', b'⟩ ⟨ζ, hζ⟩
    have e (i j) : g i j + p i * ξ j + p j * ξ i = a' * (u i * u j - v i * v j) +
        b' * (u i * v j + v i * u j) + p i * ζ j + p j * ζ i := congrFun (congrFun hζ i) j
    have z0 : ξ 0 = ζ 0 := by
      have := e 0 0
      rw [hg.time, f.u0, f.v0] at this
      exact mul_left_cancel₀ h0 (by linarith)
    have z (j) : ξ j = ζ j := by
      have := e 0 j
      rw [hg.time, f.u0, f.v0, z0] at this
      exact mul_left_cancel₀ h0 (by linarith)
    have e' (i j) : g i j = a' * (u i * u j - v i * v j) + b' * (u i * v j + v i * u j) := by
      have := e i j
      rw [z i, z j] at this
      linarith
    have Ue (j) : U j = a' * u j + b' * v j := by
      simp only [U, e']
      linear_combination (a' * u j + b' * v j) * f.uu + (b' * u j - a' * v j) * f.uv
    simp only [Prod.mk.injEq]
    constructor
    · simp only [a, Ue]
      linear_combination (-a') * f.uu - b' * f.uv
    · simp only [b, Ue]
      linear_combination (-b') * f.vv - a' * f.uv

/-! ## The sign of time, from persistence -/

/-- The second differences of a ripple with fixed shape `e` and the standing wave of `TimeSign`. -/
def standing (k : ℝ) (A A₁ A₂ : ℝ → ℝ) (e : Ripple) (x : Axis → ℝ) : Axis → Axis → Ripple :=
  fun μ ν i j => TimeSign.waveDD k A A₁ A₂ 1 x (MaxwellLattice.basisV μ) (MaxwellLattice.basisV ν) * e i j

/-- **A standing ripple obeys the mode equation of light.** -/
theorem standing_ripple_iff {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℝ) (A A₁ A₂ : ℝ → ℝ) {e : Ripple}
    (he : Transverse (Pi.single 3 1) e) (hne : e ≠ fun _ _ => 0) :
    (∀ x, SourceFree (signs σ) (standing k A A₁ A₂ e x)) ↔ TimeSign.Mode σ k A A₂ := by
  have e3 (i) : e 3 i = 0 := by simpa [Pi.single_apply] using he.across i
  have R (x : Axis → ℝ) (i j) : ricci (signs σ) (standing k A A₁ A₂ e x) i j =
      (k ^ 2 * A (x 0) - σ * A₂ (x 0)) * Real.cos (k * x 3) / 2 * e i j := by
    have v := he.volume
    rw [e3] at v
    have key : e 1 1 = -e 2 2 := by linarith
    simp only [ricci, standing, TimeSign.waveDD_basis, Fin.sum_univ_four, signs]
    simp [he.time, e3, key]
    ring
  simp only [sourceFree_iff (signs_sq hσ), R]
  constructor
  · intro H t
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
    have := H (fun l => if l = 0 then t else 0) i j
    simp at this
    rcases this with h | h
    · linarith
    · exact absurd h hj
  · intro H x i j
    rw [H (x 0)]; ring

/-- **Persistence picks one time direction for ripples too**, by the theorem used for light. -/
theorem sign_of_ripples {σ θ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h0 : 0 < θ) (h1 : θ < 2 * Real.pi)
    (H : ∀ a : ℝ × ℝ, a ≠ 0 → ∃ R, TimeSign.within R a ∧
      PersistenceMechanics.Distinguishability.Persists (TimeSign.within R) (TimeSign.flow σ θ) a) :
    signs σ = signs (-1) := by
  rw [(TimeSign.all_persist_iff hσ h0 h1).mp H]

end E8Action.LinearGravity
