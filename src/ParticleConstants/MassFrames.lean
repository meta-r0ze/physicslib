import ParticleConstants.MassHop
import ParticleAction.GappedGluedCrossing

/-! Support of the recorded return and the conditional active mass frame. -/
namespace ParticleConstants.MassFrames
open MassHop ParticleAction ParticleAction.EPLabelGen E8Constants.PacketGaugeActions
open ParticleSubstrate.ClockSymmetry E8Action.ClockAlignment E8Action.ClockRing Matrix

/-- With the channel fixed, its internal address resolves the generation. -/
theorem address {g h : Fin 3} (c : Channels)
    (e : channelE8Gen g c = channelE8Gen h c) : g = h := by
  have k : channelKeyGen g c = channelKeyGen h c := by
    unfold channelKeyGen
    rw [e]
  have w := congrArg ChannelPlacement.libraryIndex k
  rw [channelKeyGen_wallClass, channelKeyGen_wallClass] at w
  exact (show ∀ (b : Bool) (i j : Fin 3), ControlledGluedRegister.wallClass i b =
    ControlledGluedRegister.wallClass j b → i = j by decide) _ _ _ w

/-- A recorded root cannot be reinterpreted as landing on another copy. -/
theorem endpoint {g h : Fin 3} {L R : Channels} {r : V}
    (hr : r ∈ linkRoots g L R)
    (hit : internalProjection r = channelE8Gen h R - channelE8Gen g L) : g = h := by
  have e := (List.mem_filter.mp hr).2
  simp only [decide_eq_true_eq] at e
  exact address R (sub_left_inj.mp (e.symm.trans hit))

/-- Count branches without ordering packets or assigning prices. -/
def record (L R : Channels) (g : Fin 3) := (longPattern g L R).sum

theorem down (c : Fin 3) :
    record (.inl (c,1)) (.inr (.inl (c,1))) = ![16,0,32] := by
  obtain ⟨a,b,d⟩ := down_pattern c
  funext g
  fin_cases g
  · exact b.sum_eq
  · exact a.sum_eq
  · exact d.sum_eq

theorem up (c : Fin 3) :
    record (.inl (c,0)) (.inr (.inl (c,0))) = ![28,16,32] := by
  obtain ⟨a,b,d⟩ := up_pattern c
  funext g
  fin_cases g
  · exact b.sum_eq
  · exact a.sum_eq
  · exact d.sum_eq

theorem charged : record (leptonL 1) (leptonR 1) = ![16,0,32] := by
  obtain ⟨a,b,d⟩ := lepton_pattern
  funext g
  fin_cases g
  · exact b.sum_eq
  · exact a.sum_eq
  · exact d.sum_eq

theorem resolved (t : Fin 3 → ℕ) (ht : t = ![16,0,32] ∨ t = ![28,16,32]) :
    Function.Injective t ∧ t 1 < t 0 ∧ t 0 < t 2 := by
  rcases ht with rfl | rfl <;> unfold Function.Injective <;> decide

noncomputable section
open ParticleAction.GappedGluedCrossing
abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

/-- Preservation of a simple record forces a local flip to be diagonal. -/
theorem sharp {t : Fin 3 → ℕ} (ht : Function.Injective t) {A : Mat}
    (ha : Commute A (diagonal fun i => (t i : ℂ))) :
    A = diagonal (fun i => A i i) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp
  rw [diagonal_apply_ne _ hij]
  have e := congrArg (fun X : Mat => X i j) ha.eq
  simp only [mul_diagonal, diagonal_mul] at e
  by_contra h
  apply hij
  apply ht
  have he : (t i : ℂ) = t j := mul_left_cancel₀ h ((mul_comm _ _).trans e.symm)
  exact_mod_cast he

/-- The active Gram is diagonal even though the pairing crosses the cycle. -/
theorem active_gram {t : Fin 3 → ℕ} (ht : Function.Injective t) (y : Fin 3 → ℂ)
    {A B : Mat} (ha : Commute A (diagonal fun i => (t i : ℂ)))
    (hb : Commute B (diagonal fun i => (t i : ℂ))) :
    let M := B * E8Action.CompositeSchur.cycInv y * Aᴴ
    ∃ d : Fin 3 → ℂ, M * Mᴴ = diagonal d := by
  rw [sharp ht ha, sharp ht hb]
  exact ⟨_, diagonal_neutral_gram y _ _⟩

/-- Full spectral projector, including a degenerate block when values coincide. -/
theorem spectral (d : Fin 3 → ℂ) (z : ℂ) (v : Fin 3 → ℂ) :
    diagonal d *ᵥ v = z • v ↔
      diagonal (fun i => if d i = z then (1 : ℂ) else 0) *ᵥ v = v := by
  simp only [funext_iff, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  apply forall_congr'
  intro i
  by_cases e : d i = z
  · simp [e]
  · simp only [ite_eq_right e, zero_mul]
    constructor
    · intro h
      by_contra hn
      exact e (mul_right_cancel₀ (Ne.symm hn) h)
    · intro h
      rw [← h, mul_zero, mul_zero]

/-- For a simple row the projector keeps exactly one address. -/
theorem simple (d : Fin 3 → ℂ) (hd : Function.Injective d) (g : Fin 3) :
    (diagonal (fun i => if d i = d g then (1 : ℂ) else 0) : Mat) =
      diagonal (Pi.single g 1) := by
  congr 1
  funext i
  by_cases e : i = g <;> simp [hd.eq_iff, e]

/-- Columns in increasing order of either charged record. -/
def ladderFrame : Mat := fun g j => if g = (![1,0,2] j : Fin 3) then 1 else 0

theorem ladder_eigen (d : Fin 3 → ℂ) (j : Fin 3) :
    diagonal d *ᵥ ladderFrame.col j = d (![1,0,2] j) • ladderFrame.col j := by
  funext i
  rw [mulVec_diagonal]
  by_cases e : i = (![1,0,2] j : Fin 3) <;>
    simp [Matrix.col, ladderFrame, e]

/-- Relative frame in the common coordinate phase convention. -/
theorem aligned : ladderFrameᴴ * ladderFrame = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, ladderFrame]

/-- Even without record-preserving flips, an off-diagonal active entry
needs a common static input with nonzero amplitudes to both outputs. -/
theorem shared_input {M : Mat} {i j : Fin 3} (h : (M * Mᴴ) i j ≠ 0) :
    ∃ k, M i k ≠ 0 ∧ M j k ≠ 0 := by
  rw [Matrix.mul_apply] at h
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨k, fun e => hk (by rw [e, zero_mul]),
    fun e => hk (by rw [conjTranspose_apply, e, star_zero, mul_zero])⟩

/-- If each static input reaches at most one active output, even a
weighted permutation or a partial pairing leaves the same active lines. -/
theorem exclusive {M : Mat}
    (h : ∀ i j k, M i k ≠ 0 → M j k ≠ 0 → i = j) :
    M * Mᴴ = diagonal (fun i => (M * Mᴴ) i i) := by
  ext i j
  by_cases e : i = j
  · subst j
    simp
  rw [diagonal_apply_ne _ e]
  by_contra hn
  obtain ⟨k, hi, hj⟩ := shared_input hn
  exact e (h i j k hi hj)

end
end ParticleConstants.MassFrames
