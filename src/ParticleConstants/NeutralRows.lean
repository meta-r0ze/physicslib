import ParticleConstants.RowTemplate
import ParticleAction.WalkCharge
import ParticleAction.GappedGluedCrossing
import E8Action.LightSpectrum
import E8Action.RayPersistence

/-! Neutral endpoint selection and conditional wire spectra. No provision is selected. -/
noncomputable section
namespace ParticleConstants.NeutralRows
open Matrix ParticleAction ParticleAction.ProtocolInventory ParticleConstants.MassHop
open E8Constants.PacketGaugeActions E8Constants.CarrierChannels

/-- On the static bank electric neutrality picks exactly the unread partner. -/
theorem endpoint : ∀ c : Channels, active c = false →
    (electric c = electric WalkCharge.neutrino ↔ c = leptonR 0) := by
  decide +kernel

/-- Each generation pair may have an arbitrary effective link. Even charged
intermediates cannot supply an occupied static endpoint if the net link
commutes with charge and has no external charge leg. -/
theorem occupied_zero (Y : Fin 3 → Fin 3 → Matrix Channels Channels ℂ)
    (hq : ∀ i j, WalkCharge.charge * Y i j = Y i j * WalkCharge.charge)
    (i j : Fin 3) (c : Channels) (hs : active c = false) (ho : baseProtocol c ≠ none) :
    Y i j WalkCharge.neutrino c = 0 := by
  have hn : electric WalkCharge.neutrino ≠ electric c := by
    intro he
    rw [(endpoint c hs).mp he.symm] at ho
    exact ho rfl
  have h := (WalkCharge.charge_blocks _).mp (hq i j) WalkCharge.neutrino c
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast sub_ne_zero.mpr hn)

/-- One occupied wall can carry a persistent ray without exchange.
This says nothing about a two-wall Protocol or its admission. -/
theorem one_wall (ε : ℝ) :
    E8Action.RayPersistence.Persists ![ε,-ε] ![(1:ℂ),0] := by
  apply (E8Action.RayPersistence.persists_iff_single_energy _ _ ?_).2
  · refine ⟨ε, ?_⟩
    intro i
    fin_cases i <;> simp
  · intro h
    simpa using congrFun h 0

/-- With the partner restored even fixing the crossing leaves every
nonnegative Schur singular profile possible at the diagonal-flip interface. -/
theorem paired_profile (y : Fin 3 → ℂ) (hy : ∀ g, y g ≠ 0) (m : Fin 3 → ℝ) :
    let M := diagonal (fun g => (m g : ℂ) * y g) * E8Action.CompositeSchur.cycInv y *
      (diagonal (fun _ => (1:ℂ)))ᴴ
    M * Mᴴ = diagonal (fun g => (m g : ℂ)^2) := by
  dsimp only
  rw [GappedGluedCrossing.diagonal_neutral_gram]
  congr 1
  funext g
  simp [GappedGluedCrossing.neutralCycleWeight, hy, sq]

/-- For an interface with no held tier, carry or saving, the canonical
row simply passes the provision through. No inference that P vanishes. -/
theorem unheld (P : ℝ) :
    RowTemplate.row ⟨0,false,false,false,0,0⟩ P = P := by
  simp [RowTemplate.row]

open E8Action.LightSpectrum

/-- At a fixed nonzero flip, every ordered positive ratio of the two
nonzero forward singular values occurs, even with exchange symmetry. -/
theorem ratio_range (d : ℂ) (hd : d ≠ 0) (r : ℝ) (hr : 0 < r) (hu : r ≤ 1) :
    ∃ m : ℝ, 0 < m ∧ Compatible false d (r*m) m := by
  let f := fun t : ℝ => r * plusLarge 1 t - plusSmall 1 t
  have hf : Continuous f := by
    unfold f plusLarge plusSmall smallRoot plusProduct
    fun_prop
  have h1 : f 1 ≤ 0 := by
    have he : plusLarge 1 1 = plusSmall 1 1 := by norm_num [plusLarge, plusSmall]
    unfold f
    rw [he]
    nlinarith [(plus_masses 1 1).1]
  let T := 2/r
  have hT : 2 ≤ T := (le_div_iff₀ hr).mpr (by linarith)
  have hT1 : 1 ≤ T := by linarith
  have ht : 0 < T := by linarith
  have h2 : 0 ≤ f T := by
    obtain ⟨_, hb⟩ := plus_root_bounds T hT1
    have ha : 0 ≤ T^4-1 := sub_nonneg.mpr (one_le_pow₀ hT1)
    have he : r*T = 2 := by unfold T; field_simp
    unfold f plusLarge plusSmall
    rw [abs_of_nonneg ha]
    obtain ⟨hl,_⟩ := plus_root_bounds T hT1
    have h3 : T^2 ≤ T^3 := pow_le_pow_right₀ hT1 (by decide)
    have h4 : r*T^4 = 2*T^3 := by linear_combination T^3 * he
    nlinarith [mul_nonneg hr.le (show 0 ≤ smallRoot (T^4-1) (plusProduct T)-1 by nlinarith)]
  obtain ⟨t, ht', he⟩ := intermediate_value_Icc hT1 hf.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f 1) (f T) from ⟨h1,h2⟩)
  have ht1 := ht'.1
  have ht0 : 0 < t := by linarith
  let k := ‖d‖ / t
  have hk : 0 < k := div_pos (norm_pos_iff.mpr hd) ht0
  have hl := (plus_root_bounds t ht1).1
  have hp : 0 < plusSmall k t := by
    unfold plusSmall
    rw [abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ ht1))]
    exact mul_pos (by positivity) (lt_of_lt_of_le (by positivity) hl)
  refine ⟨plusLarge k t, hp.trans_le (plus_masses k t).2.1, k, t, hk, ht0.le,
    ?_, ?_, rfl⟩
  · unfold k
    field_simp
  · change plusSmall k t = r * plusLarge k t
    unfold f plusSmall plusLarge at he
    unfold plusSmall plusLarge
    linear_combination -k^2 * he

/-- Exact squared spectrum with arbitrary ordered splitting fraction.
The same flip is retained throughout, even for complex d. -/
theorem splitting_range (d : ℂ) (hd : d ≠ 0) (q : ℝ) (hq : 0 < q) (hu : q ≤ 1) :
    ∃ (K : ℂ) (k L : ℝ), 0 < k ∧ 0 < L ∧ d^3 = -(K*k*k) ∧
      ∀ x : ℝ, Polynomial.IsRoot (gram (wire false d K k k)).charpoly (x:ℂ) ↔
        x = 0 ∨ x = q*L ∨ x = L := by
  obtain ⟨m, hm, k, t, hk, _, hdn, hs, hl⟩ :=
    ratio_range d hd (Real.sqrt q) (Real.sqrt_pos.mpr hq)
      (by simpa using Real.sqrt_le_sqrt hu)
  change plusSmall k t = Real.sqrt q * m at hs
  change plusLarge k t = m at hl
  have hn : ‖(k:ℂ)‖ = k := by simp [abs_of_pos hk]
  have hr := carriers_for_flip d k hk
  refine ⟨_, k, m^2, hk, by positivity, hr, ?_⟩
  intro x
  rw [plus_spectrum _ _ _ _ k t x hk hn hn hdn hr, hs, hl, mul_pow, Real.sq_sqrt hq.le]

end ParticleConstants.NeutralRows
