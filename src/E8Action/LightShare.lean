import E8Action.WeakField
import E8Action.Machine.CarrierCost
import E8Action.Machine.CarrierParity
import E8Action.Machine.ReferenceSourceBoundary
import E8Action.MaxwellLattice
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic

/-!
# Equal carrier amplitudes and travelling waves

`block_speed` tests a differentiable branch on each separately conserved
block. Distinct mean steps obstruct a common branch, even if each block
fixes constants. `equal_mode_speed` is the full sum. `free_share_speed`
requires co-directed steps with a hold on use. An odd projection of the
internal carrier vectors gives zero instead (`packet_cancels`).

The implemented reference protocol transports port doublets and fixes the
unused coordinates. The Maxwell wave has transverse fields. Identifying
a loaded refresh operator for those fields is not settled here.
-/

noncomputable section
namespace E8Action.LightShare
open Finset Matrix

/-- Each conserved block of a differentiable branch through the equal
state must have the same mean step. A held block and a moving block
cannot continue as one such branch. -/
theorem block_speed {n : ℕ} (S : Finset (Fin n)) (hn : 0 < S.card) (C : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ)
    (into : ∀ u : Fin n → ℂ, (∑ i ∈ S, ∑ j, C i j * u j) = ∑ i ∈ S, u i)
    (outof : ∀ i, ∑ j, C i j = 1)
    {psi : ℝ → Fin n → ℂ} {psi₁ : Fin n → ℂ} {lam : ℝ → ℂ} {lam₁ : ℂ}
    (tick : ∀ k i, Complex.exp (-(Complex.I * (d i * k : ℝ))) * ∑ j, C i j * psi k j = lam k * psi k i)
    (h0 : ∀ i, psi 0 i = 1) (l0 : lam 0 = 1)
    (hpsi : ∀ i, HasDerivAt (fun k => psi k i) (psi₁ i) 0) (hlam : HasDerivAt lam lam₁ 0) :
    lam₁ = -(Complex.I * ((∑ i ∈ S, d i) / S.card : ℝ)) := by
  have phase (i : Fin n) : HasDerivAt (fun k : ℝ => Complex.exp (-(Complex.I * (d i * k : ℝ))))
      (-(Complex.I * (d i : ℝ))) 0 := by
    have h : HasDerivAt (fun k : ℝ => ((d i * k : ℝ) : ℂ)) ((d i : ℝ) : ℂ) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (d i)).ofReal_comp
    simpa using ((h.const_mul Complex.I).fun_neg).cexp
  have mix (i : Fin n) : HasDerivAt (fun k => ∑ j, C i j * psi k j) (∑ j, C i j * psi₁ j) 0 :=
    HasDerivAt.fun_sum fun j _ => (hpsi j).const_mul (C i j)
  have left := HasDerivAt.fun_sum (u := S) fun i _ => (phase i).fun_mul (mix i)
  have right := HasDerivAt.fun_sum (u := S) fun i _ => hlam.fun_mul (hpsi i)
  have same : (fun k => ∑ i ∈ S, Complex.exp (-(Complex.I * (d i * k : ℝ))) * ∑ j, C i j * psi k j) =
      fun k => ∑ i ∈ S, lam k * psi k i := funext fun k => sum_congr rfl fun i _ => tick k i
  rw [same] at left
  have e := left.unique right
  simp only [h0, l0, mul_one, outof, one_mul, mul_zero, Complex.ofReal_zero, neg_zero, Complex.exp_zero,
    sum_add_distrib, sum_const, nsmul_eq_mul] at e
  rw [into psi₁] at e
  have hn' : (S.card : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have e := add_right_cancel e
  push_cast
  rw [sum_neg_distrib, ← mul_sum] at e
  field_simp
  linear_combination -e

/-- **The equal mode moves at the average step.** `lam k` is the phase factor per tick of the wave `k`. -/
theorem equal_mode_speed {n : ℕ} (hn : 0 < n) (C : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ)
    (into : ∀ j, ∑ i, C i j = 1) (outof : ∀ i, ∑ j, C i j = 1)
    {psi : ℝ → Fin n → ℂ} {psi₁ : Fin n → ℂ} {lam : ℝ → ℂ} {lam₁ : ℂ}
    (tick : ∀ k i, Complex.exp (-(Complex.I * (d i * k : ℝ))) * ∑ j, C i j * psi k j = lam k * psi k i)
    (h0 : ∀ i, psi 0 i = 1) (l0 : lam 0 = 1)
    (hpsi : ∀ i, HasDerivAt (fun k => psi k i) (psi₁ i) 0) (hlam : HasDerivAt lam lam₁ 0) :
    lam₁ = -(Complex.I * ((∑ i, d i) / n : ℝ)) := by
  have keep (u : Fin n → ℂ) : (∑ i, ∑ j, C i j * u j) = ∑ i, u i := by
    rw [sum_comm]
    simp only [← sum_mul, into, one_mul]
  simpa using block_speed univ (by simpa using hn) C d keep outof tick h0 l0 hpsi hlam

/-- **The free share.** -/
theorem free_share_speed {n : ℕ} (p : Fin n → ℝ) :
    (∑ i, (1 - p i)) / n = WeakField.clockSpeed n (∑ i, p i) := by
  simp [WeakField.clockSpeed, sum_sub_distrib]

open CarrierEvents CarrierCost CarrierParity ReferenceSourceBoundary

/-- Every odd spatial projection of both classes cancels, for any ordering
of the sixteen services. Apply to the numerator of `equal_mode_speed`. -/
theorem packet_cancels {a b : Fin 3} (order : Fin 16 ≃ Packet a b)
    (project : (Fin 4 → ℤ) → ℝ) (odd : ∀ x, project (-x) = -project x) :
    ∑ i, project (packetVector (order i)) = 0 := by
  have zero (c : Fin 3) : ∑ x : Carrier c, project (vector x) = 0 := by
    have h := Equiv.sum_comp (antipode c) (fun x => project (vector x))
    simp only [antipode_vector, odd, sum_neg_distrib] at h
    linarith
  rw [Equiv.sum_comp order (fun x => project (packetVector x)), Fintype.sum_sum_type]
  exact (congrArg₂ (· + ·) (zero a) (zero b)).trans (add_zero _)

/-- Independent class words have at least two fixed directions. Take
(left,right) = (1,0) and (0,1). A bridge between classes is essential. -/
theorem class_constants {a b : Fin 3} (gates : List (Matrix (Packet a b) (Packet a b) ℂ))
    (locality : ∀ A ∈ gates, ∃ (e : Equiv.Perm (Carrier a)) (f : Equiv.Perm (Carrier b))
      (p t : ℝ), Function.Involutive (Equiv.sumCongr e f) ∧
      A = RootTransferPhase.phase (Equiv.sumCongr e f) p t)
    (left right : ℂ) :
    let v : Packet a b → ℂ := Sum.elim (fun _ => left) (fun _ => right)
    gates.prod *ᵥ v = v := by
  intro v
  apply word_fixes
  intro A ha
  obtain ⟨e,f,p,t,h,rfl⟩ := locality A ha
  apply phase_fixes _ h
  rw [Matrix.permMatrix_mulVec]
  funext x
  cases x <;> rfl

/-- A spatial translation independent of internal labels gives an exact
travelling branch at every wave number, even for a degenerate fixed space. -/
theorem shared_shift {ι : Type*} [Fintype ι] (C : Matrix ι ι ℂ)
    (fixed : ∀ i, ∑ j, C i j = 1) (k d : ℝ) (i : ι) :
    Complex.exp (-(Complex.I * (d*k : ℝ))) * ∑ j, C i j * (1 : ℂ) =
      Complex.exp (-(Complex.I * (d*k : ℝ))) * 1 := by
  simp only [mul_one, fixed]

open MaxwellLattice in
/-- A transverse travelling solution of the real-time Maxwell equations.
The sign of the magnetic component distinguishes the two directions.
At nonzero frequency neither branch has zero speed. -/
theorem transverse_wave (ω : ℝ) (s : ℝ) (hs : s^2 = 1) :
    let k : Fin 3 → ℂ := ![0,0,↑(s*ω)]
    let E : Fin 3 → ℂ := ![1,0,0]
    let B : Fin 3 → ℂ := ![0,↑s,0]
    dot3 k E = 0 ∧ dot3 k B = 0 ∧
      (∀ i, cross3 k E i - (ω : ℂ) * B i = 0) ∧
      (∀ i, cross3 k B i - (-1 : ℂ) * (ω : ℂ) * E i = 0) := by
  have h : (s : ℂ)^2 = 1 := by exact_mod_cast hs
  dsimp
  refine ⟨by simp [dot3, Fin.sum_univ_three], by simp [dot3, Fin.sum_univ_three], ?_, ?_⟩
  · intro i; fin_cases i <;> simp [cross3]; ring
  · intro i; fin_cases i <;> simp [cross3]
    linear_combination -(ω : ℂ) * h

section Walk
open ActualRootRepair
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- In the implemented reference walk the four unused components stay
on site for arbitrary input. Their values do not sense port occupancy. -/
theorem idle_coordinate (o : X) (e : Equiv.Perm X) (x : X)
    (c : ActualRootRepair.C) (idle : root c = c)
    (ψ : X × ActualRootRepair.C → ℂ) :
    (RootCarrierWalk.update o e *ᵥ ψ) (x,c) = ψ (x,c) := by
  have away (j : Ports) : c ≠ label j := by
    rintro rfl
    exact label_moves j idle
  have zero (u : X × Fin 4 → ℂ) :
      (RootCarrierWalk.embedding *ᵥ u) (x,c) = 0 := by
    rw [RootCarrierWalk.embedding_action, RootWalkEncoding.interface, ← mulVec_mulVec]
    simp [ActualRootRepair.embedding, mulVec, dotProduct, away]
  rw [RootCarrierWalk.update, IsometricDynamics.extend, IsometricDynamics.complement,
    add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  simp only [Pi.add_apply, Pi.sub_apply, zero, sub_zero, zero_add]

/-- At any phase other than one a reference-walk eigenvector vanishes on
the idle coordinates. It cannot be equal and nonzero over the class. -/
theorem moving_support (o : X) (e : Equiv.Perm X) (ψ : X × ActualRootRepair.C → ℂ)
    (z : ℂ) (moving : z ≠ 1) (eig : RootCarrierWalk.update o e *ᵥ ψ = z • ψ)
    (x : X) (c : ActualRootRepair.C) (idle : root c = c) : ψ (x,c) = 0 := by
  have h := idle_coordinate o e x c idle ψ
  rw [eig, Pi.smul_apply, smul_eq_mul] at h
  exact (mul_eq_zero.mp (show (z-1)*ψ (x,c) = 0 by linear_combination h)).resolve_left
    (sub_ne_zero.mpr moving)

/-- Away from the coupling site the antipodal live pair travels together.
At the exchange the two incoming doublets swap regardless of payload. -/
theorem port_arrival (o : X) (e : Equiv.Perm X) (live record : X → Fin 2 → ℂ)
    (x : X) (i : Fin 2) :
    let out := RootCarrierWalk.update o e *ᵥ RootCarrierWalk.field live record
    (out (x,label (.inl i)), out (x,label (.inr i))) =
      if x = o then (record (e x) i, live (e⁻¹ x) i)
      else (live (e⁻¹ x) i, record (e x) i) := by
  dsimp only
  rw [RootCarrierWalk.field_step]
  by_cases hx : x = o <;>
    simp [RootCarrierWalk.field, pack, encoded_coordinate, hx]

end Walk

end E8Action.LightShare
