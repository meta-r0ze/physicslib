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

/-- Every separating cut carries the same net source flux. Internal
edges cancel. This is a static balance, with no trial clock. -/
theorem dipole_cut (K : Kernel e) (a b : X) (g₂ : ℝ) (S : Finset X)
    (ha : a ∈ S) (hb : b ∉ S) :
    let φ := fun x => g₂ * (K.green x a - K.green x b)
    (∑ x ∈ S, ∑ y ∈ Sᶜ, summand e φ x y) = g₂ := by
  intro φ
  have hz : (∑ x ∈ S, ∑ y ∈ S, summand e φ x y) = 0 := by
    have h : (∑ x ∈ S, ∑ y ∈ S, summand e φ x y) =
        -(∑ x ∈ S, ∑ y ∈ S, summand e φ x y) := by
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        summand_antisymm e φ i j
    linarith
  have he : ∀ x, lap e φ x = g₂ * dipole a b x := (dipole_response K a b g₂).1
  rw [← zero_add (∑ x ∈ S, ∑ y ∈ Sᶜ, summand e φ x y), ← hz,
    ← Finset.sum_add_distrib]
  unfold lap at he
  simp_rw [Finset.sum_add_sum_compl S, he]
  simp [dipole, mul_sub, mul_ite, Finset.sum_sub_distrib, ha, hb]

open Filter Topology

/-- Transfer an infinite-lattice asymptotic to a finite family.
An O(1/L) image correction suffices only in the regime r/L → 0. -/
theorem bulk_tail (r L G Ginf : ℕ → ℝ) (C : ℝ)
    (hbulk : Tendsto (fun i => r i / L i) atTop (𝓝 0))
    (himage : ∀ᶠ i in atTop, |r i * (G i - Ginf i)| ≤ C * (r i / L i))
    (hinf : Tendsto (fun i => r i * Ginf i) atTop (𝓝 (1 / (4 * Real.pi)))) :
    Tendsto (fun i => r i * G i) atTop (𝓝 (1 / (4 * Real.pi))) := by
  have hz : Tendsto (fun i => r i * (G i - Ginf i)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun i => C * (r i / L i))
    · simpa only [Real.norm_eq_abs] using himage
    · simpa using hbulk.const_mul C
  simpa only [mul_sub, sub_add_cancel, zero_add] using hz.add hinf

end E8Action.CoulombKernel
