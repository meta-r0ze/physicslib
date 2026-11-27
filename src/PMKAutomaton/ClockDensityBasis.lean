import PMKAutomaton.JointInvariants

/-!
# Indexed basis for pointwise-fixed pure-clock five-site densities

This basis concerns pure clock densities fixed at each window by common
clock advance. It is not a complete basis of coupled packet/marker densities,
nor a quotient of additive functionals by spatial differences.

There are 43^4 relative-reading patterns. Their indicator densities give a
unique expansion of every pointwise-fixed pure-clock density over Q.
JointInvariants.clock_density_conserved turns each into an additive invariant.
Thus the unrestricted radius-two problem already has a large clock sector;
it cannot be replaced by a short list of particle charges.
-/
noncomputable section
namespace PMKAutomaton.ClockDensityBasis
abbrev Word := Fin 5 → Fin 43
abbrev Pattern := Fin 4 → Fin 43

def relative (w : Word) : Pattern := fun j => w j.succ-w 0

def representative (a : Pattern) : Word := Fin.cases 0 a

theorem relative_representative (a : Pattern) : relative (representative a) = a := by
  funext j
  simp [relative,representative]

theorem representative_relative (w : Word) : representative (relative w) = fun j => w j-w 0 := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [representative]
  · simp [relative,representative]

/-- Local indicator basis, before quotienting by zero-sum spatial densities. -/
def indicator (a : Pattern) (w : Word) : ℚ := if a = relative w then 1 else 0

theorem phase_shift_iterate : ∀ t u : Fin 43, (finRotate 43)^[t.val] u = t+u := by decide +kernel

theorem invariant_under_shift (f : Word → ℚ)
    (h : ∀ w, f (SiteClockReading.advance _ w) = f w) (t : Fin 43) (w : Word) :
    f (fun j => t+w j) = f w := by
  have hi : ∀ n : ℕ, f ((SiteClockReading.advance _)^[n] w) = f w := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',h,ih]
  have he : ((SiteClockReading.advance _)^[t.val] w) = fun j => t+w j := by
    funext j
    rw [SiteClockReading.iterate_reading,phase_shift_iterate]
  rw [← he]
  exact hi t.val

theorem relative_normal_form (f : Word → ℚ)
    (h : ∀ w, f (SiteClockReading.advance _ w) = f w) (w : Word) :
    f w = f (representative (relative w)) := by
  have hs := invariant_under_shift f h (-(w 0)) w
  have he : (fun j => -(w 0)+w j) = representative (relative w) := by
    rw [representative_relative]
    funext j
    abel
  rw [he] at hs
  exact hs.symm

theorem indicator_expansion (f : Word → ℚ)
    (h : ∀ w, f (SiteClockReading.advance _ w) = f w) (w : Word) :
    f w = ∑ a : Pattern, f (representative a)*indicator a w := by
  simp only [indicator]
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact relative_normal_form f h w

theorem expansion_unique (f : Word → ℚ) (coefficients : Pattern → ℚ)
    (h : ∀ w, f w = ∑ a : Pattern, coefficients a*indicator a w) (a : Pattern) :
    coefficients a = f (representative a) := by
  have hs := h (representative a)
  simp [indicator,relative_representative] at hs
  exact hs.symm

theorem density_index_count : Fintype.card Pattern = 3418801 := by
  norm_num [Pattern]

end PMKAutomaton.ClockDensityBasis
