import ParticleSubstrate.RootFermion
import E8Action.SpinorVertex

/-!
# The aligned-root line's vertex and its continuum gap

The contracted electromagnetic vertex of a wall line is its block's finite difference
(`SpinorVertex.propagator_ward`, `LoopWard.loop_ward`). This module bounds that difference for the
aligned-root block `RootFermion.rootBlock a m0 k = kinetic + (scalar − m0) β` against its linear
part.

Each root `d` enters through its phase `φ_d(k) = n_d·k`: the kinetic vector through `sin φ_d` and the
scalar through `cos φ_d`. With `w = k + q/2`, `sin φ_d(k + q) − sin φ_d(k) = 2 sin(φ_d(q)/2) cos φ_d(w)`
and `cos φ_d(k + q) − cos φ_d(k) = −2 sin φ_d(w) sin(φ_d(q)/2)`.

* `lin a q`: the linear part, `linⱼ = −Σ_d a_d (n_dⱼ/|n_d|) φ_d(q)`.
* `root_ward_gap`: every entry of `H(k + q) − H(k) − Σⱼ linⱼ αⱼ` is at most
  `3 Σ_d |a_d| ε(φ_d(q), φ_d(w)) + Σ_d |a_d| |φ_d(q)| |φ_d(w)|`, with
  `ε(t, w) = |t|³/24 + |t| w²/2` (`SpinorVertex.coeff_gap`). The first sum is the kinetic part;
  the second is the Wilson scalar's, first order in `w`.
* `lin_fixed`: at the fixed rates `linⱼ = −qⱼ`: the continuum vertex `−Σⱼ qⱼ αⱼ` (unit speed; the
  sign is the root line's reflected momentum, `vector_fixed`). `fixed_ward_gap` states the gap there.

At physical momenta `q, w = O(a)` in lattice units, so the kinetic remainder is `O(a²)` relative
to the vertex and the Wilson remainder `O(a)`. Both vanish in the continuum limit.
-/

noncomputable section
namespace ParticleSubstrate.RootVertex
open Matrix E8Action E8Action.ConcreteFermion ParticleSubstrate.WilsonRoots ParticleSubstrate.RootFermion

/-! ## List sums -/

lemma list_sum_sub3 {ι : Type*} (l : List ι) (f g h : ι → ℝ) :
    -(l.map f).sum - -(l.map g).sum - -(l.map h).sum =
      (l.map fun d => -(f d - g d - h d)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons]; linarith [ih]

lemma list_sum_sub {ι : Type*} (l : List ι) (f g : ι → ℝ) :
    (l.map f).sum - (l.map g).sum = (l.map fun d => f d - g d).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons]; linarith [ih]

lemma list_abs_le {ι : Type*} (l : List ι) (f g : ι → ℝ) (h : ∀ d ∈ l, |f d| ≤ g d) :
    |(l.map f).sum| ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h x List.mem_cons_self
    have h2 := ih fun d hd => h d (List.mem_cons_of_mem _ hd)
    exact (abs_add_le _ _).trans (by linarith)

/-! ## Phases and directions -/

lemma phase_add (d : Datum) (k q : Fin 3 → ℝ) :
    datumPhase d (k + q) = datumPhase d k + datumPhase d q := by
  simp only [datumPhase, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The midpoint momentum `w = k + q/2`. -/
def mid (k q : Fin 3 → ℝ) : Fin 3 → ℝ := fun j => k j + q j / 2

lemma phase_mid (d : Datum) (k q : Fin 3 → ℝ) :
    datumPhase d (mid k q) = datumPhase d k + datumPhase d q / 2 := by
  unfold datumPhase mid
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma entries_le : ∀ d ∈ rootData, ∀ j : Fin 3, |d.2 j| ≤ 1 := by decide +kernel

lemma dir_le (d : Datum) (hd : d ∈ rootData) (j : Fin 3) : |(d.2 j : ℝ) / datumLength d| ≤ 1 := by
  have hlen : 1 ≤ datumLength d := by
    unfold datumLength
    split_ifs
    · rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
    · simp
  have hn : |(d.2 j : ℝ)| ≤ 1 := by exact_mod_cast entries_le d hd j
  rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < datumLength d)]
  exact (div_le_self (abs_nonneg _) hlen).trans hn

lemma beta_entry_bound (x y : Fin 4) : ‖beta x y‖ ≤ 1 := by
  fin_cases x <;> fin_cases y <;> simp [beta]

/-! ## The gap -/

/-- The per-root vertex remainder `ε(t, w) = |t|³/24 + |t| w²/2`. -/
def eps (t w : ℝ) : ℝ := |t| ^ 3 / 24 + |t| * w ^ 2 / 2

/-- The linear part of the vertex. -/
def lin (a q : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  -(rootData.map fun d => a d.1 * ((d.2 j : ℝ) / datumLength d) * datumPhase d q).sum

/-- The kinetic part of the gap. -/
def kinGap (a k q : Fin 3 → ℝ) : ℝ :=
  (rootData.map fun d => |a d.1| * eps (datumPhase d q) (datumPhase d (mid k q))).sum

/-- The Wilson scalar part of the gap. -/
def scalGap (a k q : Fin 3 → ℝ) : ℝ :=
  (rootData.map fun d => |a d.1| * (|datumPhase d q| * |datumPhase d (mid k q)|)).sum

lemma vector_diff (a k q : Fin 3 → ℝ) (j : Fin 3) :
    |vector a (k + q) j - vector a k j - lin a q j| ≤ kinGap a k q := by
  unfold vector lin kinGap
  rw [list_sum_sub3]
  refine list_abs_le _ _ _ fun d hd => ?_
  rw [abs_neg, phase_add]
  have hs : Real.sin (datumPhase d k + datumPhase d q) - Real.sin (datumPhase d k) =
      2 * Real.sin (datumPhase d q / 2) * Real.cos (datumPhase d (mid k q)) := by
    rw [Real.sin_sub_sin, phase_mid]
    ring_nf
  have e : a d.1 * ((d.2 j : ℝ) / datumLength d) * Real.sin (datumPhase d k + datumPhase d q) -
      a d.1 * ((d.2 j : ℝ) / datumLength d) * Real.sin (datumPhase d k) -
      a d.1 * ((d.2 j : ℝ) / datumLength d) * datumPhase d q =
      a d.1 * ((d.2 j : ℝ) / datumLength d) *
        (2 * Real.sin (datumPhase d q / 2) * Real.cos (datumPhase d (mid k q)) - datumPhase d q) := by
    rw [← hs]; ring
  rw [e, abs_mul, abs_mul]
  have hc := SpinorVertex.coeff_gap (datumPhase d q) (datumPhase d (mid k q))
  have hdir := dir_le d hd j
  have he0 : 0 ≤ eps (datumPhase d q) (datumPhase d (mid k q)) := by unfold eps; positivity
  unfold eps at he0 ⊢
  calc |a d.1| * |(d.2 j : ℝ) / datumLength d| *
        |2 * Real.sin (datumPhase d q / 2) * Real.cos (datumPhase d (mid k q)) - datumPhase d q|
      ≤ |a d.1| * 1 * (|datumPhase d q| ^ 3 / 24 +
          |datumPhase d q| * datumPhase d (mid k q) ^ 2 / 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hdir (abs_nonneg _)) hc (abs_nonneg _)
          (by positivity)
    _ = _ := by ring

lemma scalar_diff (a k q : Fin 3 → ℝ) : |WilsonRoots.scalar a (k + q) - WilsonRoots.scalar a k| ≤ scalGap a k q := by
  unfold WilsonRoots.scalar scalGap
  rw [list_sum_sub]
  refine list_abs_le _ _ _ fun d _ => ?_
  rw [phase_add, ← mul_sub, Real.cos_sub_cos, abs_mul]
  have h1 : (datumPhase d k + datumPhase d q + datumPhase d k) / 2 = datumPhase d (mid k q) := by
    rw [phase_mid]; ring
  have h2 : (datumPhase d k + datumPhase d q - datumPhase d k) / 2 = datumPhase d q / 2 := by ring
  rw [h1, h2]
  have hw := Real.abs_sin_le_abs (x := datumPhase d (mid k q))
  have hq := Real.abs_sin_le_abs (x := datumPhase d q / 2)
  rw [abs_div, abs_two] at hq
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_mul, abs_mul, abs_neg, abs_two]
  calc 2 * |Real.sin (datumPhase d (mid k q))| * |Real.sin (datumPhase d q / 2)|
      ≤ 2 * |datumPhase d (mid k q)| * (|datumPhase d q| / 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num)) hq (abs_nonneg _) (by positivity)
    _ = |datumPhase d q| * |datumPhase d (mid k q)| := by ring

lemma block_diff (a : Fin 3 → ℝ) (m0 : ℝ) (k q : Fin 3 → ℝ) :
    rootBlock a m0 (k + q) - rootBlock a m0 k - ∑ j, (lin a q j : ℂ) • alpha j =
      ∑ j, ((vector a (k + q) j - vector a k j - lin a q j : ℝ) : ℂ) • alpha j +
        ((WilsonRoots.scalar a (k + q) - WilsonRoots.scalar a k : ℝ) : ℂ) • beta := by
  simp only [rootBlock, kinetic, PinAction.spatial, Fin.sum_univ_three,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  push_cast
  module

lemma entry_bound (c : Fin 3 → ℝ) (t : ℝ) (x y : Fin 4) :
    ‖(∑ j, (c j : ℂ) • alpha j + (t : ℂ) • beta) x y‖ ≤ ∑ j, |c j| + |t| := by
  rw [Matrix.add_apply, Matrix.sum_apply]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => ?_)) ?_)
  · rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (SpinorVertex.alpha_entry_bound j x y)
  · rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (beta_entry_bound x y)

/-- **The root vertex is its linear part plus a bounded remainder**, entry by entry. -/
theorem root_ward_gap (a : Fin 3 → ℝ) (m0 : ℝ) (k q : Fin 3 → ℝ) (x y : Fin 4) :
    ‖(rootBlock a m0 (k + q) - rootBlock a m0 k - ∑ j, (lin a q j : ℂ) • alpha j) x y‖ ≤
      3 * kinGap a k q + scalGap a k q := by
  rw [block_diff]
  refine (entry_bound (fun j => vector a (k + q) j - vector a k j - lin a q j)
    (WilsonRoots.scalar a (k + q) - WilsonRoots.scalar a k) x y).trans ?_
  have h0 := vector_diff a k q 0
  have h1 := vector_diff a k q 1
  have h2 := vector_diff a k q 2
  have hs := scalar_diff a k q
  simp only [Fin.sum_univ_three]
  linarith

/-- **At the fixed rates the linear part is the continuum vertex** `−qⱼ`. -/
theorem lin_fixed (q : Fin 3 → ℝ) (j : Fin 3) : lin FixedWalk.fixedRates q j = -q j := by
  have hn := ne_of_gt (Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num))
  fin_cases j <;>
    norm_num [lin, rootData, datumPhase, datumLength, Fin.sum_univ_three, FixedWalk.fixedRates] <;>
    field_simp <;> ring

/-- **The fixed-rate vertex gap.** -/
theorem fixed_ward_gap (m0 : ℝ) (k q : Fin 3 → ℝ) (x y : Fin 4) :
    ‖(rootBlock FixedWalk.fixedRates m0 (k + q) - rootBlock FixedWalk.fixedRates m0 k -
        ∑ j, ((-q j : ℝ) : ℂ) • alpha j) x y‖ ≤
      3 * kinGap FixedWalk.fixedRates k q + scalGap FixedWalk.fixedRates k q := by
  have h := root_ward_gap FixedWalk.fixedRates m0 k q x y
  simp only [lin_fixed] at h
  exact h

end ParticleSubstrate.RootVertex
