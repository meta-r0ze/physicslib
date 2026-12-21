import E8Action.CoulombKernel

/-! ## Static response on a closed finite substrate

Invert on the neutral subspace. Symmetry follows from reciprocity of
the same adjacency, without assuming a Green matrix. -/
noncomputable section
namespace E8Action.CoulombKernel
open E8Action.ResponseLaw

variable {X : Type*} [Fintype X] [DecidableEq X] (e : Fin 3 → Equiv.Perm X)

def lapMap : (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun f := lap e f
  map_add' f g := by
    funext x
    simp only [lap, summand, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (by intros; ring)
  map_smul' a f := by
    funext x
    simp only [lap, summand, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (by intros; ring)

/-- The doubled quadratic field action, polarized. -/
theorem green_identity (f g : X → ℝ) :
    2 * (∑ x, f x * lap e g x) =
      ∑ x, ∑ y, w e x y * (f x - f y) * (g x - g y) := by
  let a := fun x y => f x * summand e g x y
  have hh : (∑ x, f x * lap e g x) = ∑ x, ∑ y, a x y := by
    simp only [a,lap,Finset.mul_sum]
  rw [hh,two_mul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold a summand
  rw [w_symm e y x]
  ring

theorem reciprocity (f g : X → ℝ) :
    (∑ x, f x * lap e g x) = ∑ x, g x * lap e f x := by
  have h := green_identity e f g
  have k := green_identity e g f
  simp_rw [mul_right_comm (w e _ _) (g _ - g _) (f _ - f _)] at k
  linarith

variable [Nonempty X]

/-- Charge balance is sufficient as well as necessary. -/
theorem solvable_iff (hc : Connected e) (s : X → ℝ) :
    (∃ f : X → ℝ, (∀ x, lap e f x = s x) ∧ ∑ x, f x = 0) ↔ ∑ x, s x = 0 := by
  constructor
  · rintro ⟨f,h,-⟩
    exact response_source_neutral e f s h
  intro hs
  let Z : Submodule ℝ (X → ℝ) := {
    carrier := {f | ∑ x, f x = 0}
    zero_mem' := by simp
    add_mem' := by
      intro f g hf hg
      change ∑ x, (f x + g x) = 0
      rw [Finset.sum_add_distrib,show ∑ x, f x = 0 from hf,zero_add]
      exact hg
    smul_mem' := by
      intro a f hf
      change ∑ x, a * f x = 0
      rw [← Finset.mul_sum,show ∑ x, f x = 0 from hf,mul_zero] }
  let L : Z →ₗ[ℝ] Z := ((lapMap e).comp Z.subtype).codRestrict Z
    (fun f => lap_sum_zero e f.val)
  have hi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    obtain ⟨a,ha⟩ := harmonic_const_of_connected hc f.val
      (fun x => congrArg (fun z : Z => z.val x) hf)
    have hz : ∑ x, f.val x = 0 := f.property
    simp [ha] at hz
    apply Subtype.ext
    funext x
    rw [ha]
    simpa using hz
  obtain ⟨f,hf⟩ := LinearMap.surjective_of_injective hi (⟨s,hs⟩ : Z)
  exact ⟨f.val,fun x => congrArg (fun z : Z => z.val x) hf,f.property⟩

theorem kernel_exists (hc : Connected e) : Nonempty (Kernel e) := by
  choose f hf hz using fun y : X => (solvable_iff e hc _).2 (neutral_source_sum_zero y)
  refine ⟨⟨fun x y => f y x,fun x y => hf y x,?_,hz⟩⟩
  intro x y
  have h := reciprocity e (f y) (f x)
  simp_rw [hf,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hz] at h
  simpa [mul_ite] using h

end E8Action.CoulombKernel
