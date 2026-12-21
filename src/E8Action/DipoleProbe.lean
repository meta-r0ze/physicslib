import E8Action.NeutralInverse

/-! ## Two maintained unit charges

The point sources and the scalar quadratic field price are the probe
conventions. Subtract the two diagonal self terms before taking a
distance limit. The finite graph has no intrinsic infinity. -/
noncomputable section
namespace E8Action.CoulombKernel
open E8Action.ResponseLaw
variable {X : Type*} [Fintype X] [DecidableEq X] {e : Fin 3 → Equiv.Perm X}

/-- Unit positive and negative records. Separation is a choice of
distinct sites. Coincident sites cancel by the same formula. -/
def dipole (a b x : X) : ℝ := (if x = a then 1 else 0) - (if x = b then 1 else 0)

theorem dipole_response (K : Kernel e) (a b : X) (g₂ : ℝ) :
    let φ := fun x => g₂ * (K.green x a - K.green x b)
    (∀ x, lap e φ x = g₂ * dipole a b x) ∧ (∑ x, φ x) = 0 ∧
    (∑ x, dipole a b x) = 0 := by
  intro φ
  refine ⟨fun x => ?_,?_,?_⟩
  · change (lapMap e (g₂ • ((fun y => K.green y a) - (fun y => K.green y b)))) x = _
    rw [map_smul,map_sub]
    change g₂ * (lap e (fun y => K.green y a) x - lap e (fun y => K.green y b) x) = _
    rw [K.lap_green,K.lap_green,dipole]
    ring
  · simp only [φ,← Finset.mul_sum,Finset.sum_sub_distrib,K.mean_zero,sub_self,mul_zero]
  · simp [dipole,Finset.sum_sub_distrib]

theorem dipole_energy (K : Kernel e) (a b : X) :
    pairEnergy K (dipole a b) = K.green a a + K.green b b - 2 * K.green a b := by
  have eval (f : X → ℝ) : (∑ x, dipole a b x * f x) = f a - f b := by
    simp [dipole,sub_mul,ite_mul,Finset.sum_sub_distrib]
  unfold pairEnergy
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [eval]
  simp_rw [eval]
  rw [K.symm b a]
  ring

/-- The action of the response is the gradient work on the undirected
edges. The last term is the interaction remaining after self subtraction. -/
theorem incremental_action (K : Kernel e) (a b : X) (g₂ : ℝ) (hg : 0 < g₂) :
    let φ := fun x => g₂ * (K.green x a - K.green x b)
    let A := (∑ x, ∑ y, w e x y * (φ x - φ y) * (φ x - φ y)) / (4*g₂)
    A = g₂ / 2 * pairEnergy K (dipole a b) ∧
    A - g₂ / 2 * (K.green a a + K.green b b) = -g₂ * K.green a b := by
  intro φ A
  have hv : (∑ x, φ x * (g₂ * dipole a b x)) = g₂ * (φ a - φ b) := by
    simp [dipole,mul_sub,mul_ite,Finset.sum_sub_distrib]
    ring
  have hh : A = g₂ / 2 * pairEnergy K (dipole a b) := by
    unfold A
    rw [← green_identity,dipole_energy]
    have he : ∀ x, lap e φ x = g₂ * dipole a b x := (dipole_response K a b g₂).1
    simp_rw [he]
    rw [hv]
    unfold φ
    rw [K.symm b a]
    field_simp
    ring
  refine ⟨hh,?_⟩
  rw [hh,dipole_energy]
  ring

/-- For a sequence of separated probes the coefficient of attraction
is the field stiffness factor times the Green tail. Geometry and
distance normalization must supply that tail. -/
theorem attraction_limit (g₂ L : ℝ) (r G : ℕ → ℝ)
    (h : Filter.Tendsto (fun n => r n * G n) Filter.atTop (nhds L)) :
    Filter.Tendsto (fun n => -r n * (-g₂ * G n)) Filter.atTop (nhds (g₂ * L)) := by
  convert h.const_mul g₂ using 1
  funext n
  ring

end E8Action.CoulombKernel
