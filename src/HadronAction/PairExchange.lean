import HadronAction.BaryonTick

/-! Equal pair generators on one spin fibre. The cover acts on ports.
Neither its marker nor the colour permutation supplies an exchange angle. -/
noncomputable section
namespace HadronAction.PairExchange
open BaryonTick E8Action.ColourSinglet

/-- Symmetric component on three binary spins. -/
def sym (v : Fibre) : Fibre := fun a b c => (v a b c + v b c a + v c a b) / 3

theorem project (v : Fibre) : sym (sym v) = sym v := by
  funext a b c
  simp only [sym]
  ring

/-- NucleonSpin.triplets in a fixed flavour fibre. Each term is
(I + swap)/2. Thus H has levels 3/2 on ker sym and 3 on its range. -/
theorem generator (v : Fibre) (a b c : Bool) :
    (v a b c + v b a c)/2 + (v a b c + v a c b)/2 + (v a b c + v c b a)/2 =
    (3/2 : ℂ) * (v a b c + sym v a b c) := by
  cases a <;> cases b <;> cases c <;> simp only [sym] <;> ring

/-- Spectral evolution for z = exp(-i 3θ/2), θ per pair per tick.
The symmetric sector has multiplier z². -/
def step (z : ℂ) (v : Fibre) : Fibre := z • (v + (z - 1) • sym v)

theorem levels (z : ℂ) (v : Fibre) :
    step z (v - sym v) = z • (v - sym v) ∧
    step z (sym v) = z^2 • sym v := by
  have h : sym (v - sym v) = 0 := by
    funext a b c
    simp only [sym,Pi.sub_apply,Pi.zero_apply]
    ring
  constructor
  · simp [step,h]
  · rw [step,project]
    funext a b c
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring

/-- Per-pair angle θ. The two phases differ by 3θ/2 before
wrapping. The normalized multiplier has modulus one for every θ. -/
theorem angle_levels (θ : ℝ) (v : Fibre) :
    let z := Complex.exp (-Complex.I * (3/2) * θ)
    ‖z‖ = 1 ∧ step z (v - sym v) = z • (v - sym v) ∧
    step z (sym v) = Complex.exp (-Complex.I * 3 * θ) • sym v := by
  intro z
  refine ⟨?_, (levels z v).1, ?_⟩
  · simp [z, Complex.norm_exp]
  · rw [(levels z v).2, sq]
    unfold z
    rw [← Complex.exp_add]
    congr 2
    ring

/-- Apply the lower eigenvalue to the actual p and n flavour slices. -/
theorem nucleon (z : ℂ) (v : HadronSubstrate.AxialCount.Vec)
    (hv : v = HadronSubstrate.AxialCount.proton ∨ v = HadronSubstrate.AxialCount.neutron)
    (i j k : Bool) :
    let f : Fibre := fun a b c => component v i j k a b c
    step z f = z • f := by
  intro f
  have h : spinStep true f = f := nucleon_phase true v hv i j k
  have h0 : sym f = 0 := by
    funext a b c
    have he := congrFun (congrFun (congrFun h a) b) c
    change f a b c - 2 * sym f a b c = f a b c at he
    change sym f a b c = 0
    linear_combination -he / 2
  simp [step,h0]

theorem compose (z w : ℂ) (v : Fibre) : step z (step w v) = step (z*w) v := by
  funext a b c
  simp only [step, sym, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

theorem undo (z : ℂ) (hz : z ≠ 0) (v : Fibre) : step z⁻¹ (step z v) = v := by
  rw [compose, inv_mul_cancel₀ hz]
  simp [step]

/-- The colour transposition supplies a minus on ε, but it
intertwines with every strength on the spin fibre. -/
theorem colour_swap (z : ℂ) (v : Fibre) (a b c : Fin 3) :
    step z (eps3 b a c • v) = -(eps3 a b c • step z v) := by
  rw [(colour_laws a b c).2.1]
  funext i j k
  simp only [step, sym, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
  ring

/-- Both overlapping singlets acquire z. The full tick preserves
their rays but violates action_forced's vector return for z ≠ 1. -/
theorem singlet_phase (z : ℂ) (v : Fibre)
    (h : (∀ a b c, v b a c = -v a b c) ∨ (∀ a b c, v a c b = -v a b c)) :
    step z v = z • v := by
  have hv : sym v = 0 := by
    funext a b c
    rcases h with h | h
    · have d (i k) : v i i k = 0 := by linear_combination (h i i k) / 2
      cases a <;> cases b <;> cases c <;> simp [sym,d,h false true]
    · have d (i k) : v k i i = 0 := by linear_combination (h k i i) / 2
      cases a <;> cases b <;> cases c <;> simp [sym,d,h _ false true]
  simp [step,hv]

/-- Removing the common z leaves exactly the collective gate.
At z = -1 this is the previously constructed reflection. -/
theorem reflection (v : Fibre) : step (-1) v = -spinStep true v := by
  funext a b c
  simp [step,sym,spinStep]
  ring

/-- A single pair pulse at triplet multiplier u = exp(-i θ).
The symmetric part is multiplied by u and the antisymmetric part stays. -/
def pulse (u : ℂ) (swap : Fibre → Fibre) (v : Fibre) : Fibre :=
  v + ((u - 1) / 2) • (v + swap v)

/-- Once each, in order 12, 23, 13. -/
def serial (u : ℂ) (v : Fibre) : Fibre :=
  pulse u (fun f a b c => f c b a)
    (pulse u (fun f a b c => f a c b)
      (pulse u (fun f a b c => f b a c) v))

/-- A fixed order breaks 12 symmetry even on an input symmetric in
12. Relabelling gives the same obstruction for any first pair. -/
theorem serial_defect (u : ℂ) :
    serial u probe false true false - serial u probe true false false =
      u * ((u - 1)/2)^2 := by
  simp [serial,pulse,probe]
  ring

theorem serial_symmetric_iff (u : ℂ) (hu : u ≠ 0) :
    serial u probe false true false = serial u probe true false false ↔ u = 1 := by
  rw [← sub_eq_zero, serial_defect]
  simp [hu, sub_eq_zero]

end HadronAction.PairExchange
