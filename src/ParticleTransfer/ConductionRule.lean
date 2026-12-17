import ParticleAction.Catalogue
import ParticleAction.ProtocolInventory
import ParticleTransfer.HalfTurnAperture
import ParticleTransfer.TransferGraph
import ParticleTransfer.CKM
import ParticleTransfer.PMNS
import ParticleTransfer.VubSeriesPath

/-!
# Conditional readout of channel conductances

The quark 12 share uses interface-limited conduction. The same equal-share
arithmetic gives π/10 on ten channels. Applying it to lepton 12 on the
omitted chart requires a separate booking on the entire jump.
`LeptonRoutes.one_leg_chart` gives the chart test.

The sector rule reads G as an amplitude off the axis and as a probability
on the axis. `passages` counts probability factors, distinct from the
geometric legs in NodeBoundary. The lepton 13 proposal adds three
parallel one-leg weights. No path measurement inside the coherent
transfer is implied by evaluating its squared amplitude.
-/

noncomputable section
namespace ParticleTransfer.ConductionRule

/-- The in-cycle channel share for `N` channels. -/
def share (N : ℕ) : ℝ := Real.pi / N

/-- **Quark rule: the share is the mixing amplitude, `s₁₂ = π/14`.** -/
theorem quark_rule : share 14 = CKM.s12 := by
  unfold share CKM.s12; norm_num

/-- **Lepton rule: the share is the mixing probability, `sin²θ₁₂ = π/10`.** -/
theorem lepton_rule : share 10 = PMNS.sineSquared 0 := by
  unfold share; norm_num [PMNS.sineSquared]

/-- **The sector readout.** A path conductance `G` as a mixing amplitude: `G` itself for a colour
(off-axis) transfer, `√G` for a lepton-axis transfer (whose probability is `G`). -/
noncomputable def readout (onAxis : Bool) (G : ℝ) : ℝ := if onAxis then Real.sqrt G else G

theorem readout_quark_12 : readout false (share 14) = CKM.s12 := by
  simp [readout, quark_rule]

theorem readout_lepton_12 : readout true (share 10) = PMNS.sine 0 := by
  simp only [readout, ↓reduceIte]
  rw [lepton_rule]; rfl

theorem readout_quark_13 :
    readout false (VubSeriesPath.seriesAdmittance
      [E8Substrate.geometricIndex, E8Substrate.geometricIndex, Real.pi]) = CKM.s13 := by
  simp only [readout, Bool.false_eq_true, ↓reduceIte]
  exact VubSeriesPath.vub_is_path

/-- Three one-leg channels in parallel, each of admittance `α = 1/Z`. -/
theorem parallel_three :
    (∑ _i : Fin 3, 1 / E8Substrate.geometricIndex) = PMNS.sineSquared 2 := by
  simp [PMNS.sineSquared, div_eq_mul_inv]

theorem readout_lepton_13 :
    readout true (∑ _i : Fin 3, 1 / E8Substrate.geometricIndex) = PMNS.sine 2 := by
  simp only [readout, ↓reduceIte]
  rw [parallel_three]; rfl

/-- **Passages per event (candidate reading of the readout).** The records an event moves across
the interface: a lepton-axis record is its own owner, one passage; a colour record runs inside a
composite that owns its closing path (ParticleConstants `BoundaryHolonomyOwnsPath`, `CoveringAtRest`: the runner
includes, the owner saves), so the event moves the runner and the owner, two passages. -/
def passages (onAxis : Bool) : ℕ := if onAxis then 1 else 2

/-- **The readout is the passage count.** With each passage of probability `G`, the event's
probability `G ^ passages` is the square of `readout`. -/
theorem readout_sq_passages (onAxis : Bool) {G : ℝ} (hG : 0 ≤ G) :
    readout onAxis G ^ 2 = G ^ passages onAxis := by
  cases onAxis
  · simp [readout, passages]
  · simp [readout, passages, Real.sq_sqrt hG]


open ParticleAction.Catalogue ParticleAction.ProtocolInventory

/-- The channel's colour screen is independent of sign and generation. -/
theorem axis_screen : ∀ m : SignedMatter,
    colourSinglet (.inl m) ↔ colourBulk m.2.2 = false := by decide +kernel

/-- One runner is mandatory. A lone passage needs isolation. If an
isolated runner can go alone and one additional local closure suffices
otherwise, Economy fixes the passage count at the particle interface. -/
theorem least_passages (m : SignedMatter) (fits : ℕ → Prop)
    (positive : ∀ n, fits n → 0 < n)
    (alone : fits 1 ↔ colourSinglet (.inl m))
    (closure : ¬ colourSinglet (.inl m) → fits 2) :
    IsLeast {n | fits n} (passages (!colourBulk m.2.2)) := by
  rw [axis_screen] at alone closure
  cases h : colourBulk m.2.2
  · exact ⟨alone.mpr h, fun _ hn => positive _ hn⟩
  · have he : colourBulk m.2.2 ≠ false := by simp [h]
    refine ⟨closure he, ?_⟩
    intro n hn
    have hp := positive n hn
    have hne : n ≠ 1 := by intro h1; subst n; exact he (alone.mp hn)
    change 2 ≤ n
    omega

/-- Local conditional amplitudes compose without retaining a path tag.
Closure here is equality of the two conditional squared moduli. -/
theorem coherent_passages (axis : Bool) (a b : ℂ)
    (hc : ¬axis = true → Complex.normSq b = Complex.normSq a) :
    Complex.normSq (if axis then a else a*b) =
      readout axis (Complex.normSq a) ^ 2 := by
  rw [readout_sq_passages axis (Complex.normSq_nonneg _)]
  cases axis
  · simp [passages, hc (by decide), pow_two]
  · simp [passages]

open ParticleSubstrate.SubstrateSchedule E8Substrate.E8Values

/-- Two complete fourteen-offer scans fit, in time order, outside every
reference visit. This is a capacity witness, without any assumption
that time order also matches a prescribed carrier ordering. -/
theorem two_scans {o : Choice} (C : VectorChart o) (R : Refresh) :
    ∃ t : Fin 28 ↪o Fin Delta,
      (∀ i, t i ∈ R.active ∧ t i ∉ bookedSlots R C.axisBooking) ∧
      ∀ i j : Fin 14, t ⟨i.val, by omega⟩ < t ⟨14+j.val, by omega⟩ := by
  let S := bookedSlots R (remaining C.axisBooking)
  have h : S.card = 28 := (booked_card R _).trans C.residual
  refine ⟨S.orderEmbOfFin h, ?_, ?_⟩
  · intro i
    have hi := S.orderEmbOfFin_mem h i
    refine ⟨(reference_fits R _).1 hi, ?_⟩
    intro hb
    obtain ⟨x,hx,ex⟩ := Finset.mem_image.mp hi
    obtain ⟨y,hy,ey⟩ := Finset.mem_image.mp hb
    have eq : x = y := R.label.injective (Subtype.ext (ex.trans ey.symm))
    exact (Finset.mem_sdiff.mp hx).2 (eq.symm ▸ hy)
  · intro i j
    apply (S.orderEmbOfFin h).strictMono
    change i.val < 14 + j.val
    omega

/-- An inverse colour leg closes a runner coherently for arbitrary
scalar weights. Colour cancellation alone gives no scalar normalization. -/
theorem colour_return (U : Matrix (Fin 3) (Fin 3) ℂ)
    (hu : U * star U = 1) (a b : ℂ) :
    (a • U) * (b • star U) = (a*b) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, hu, smul_smul]

/-- Closure on each passage separately leaves exactly the second
total free. With the runner on the half-turn, matching a single
conditional weight is equivalent to a second full half-turn. -/
theorem equal_weight_iff (a b : Fin 14 → ℂ)
    (ha : ∀ σ : Equiv.Perm (Fin 14), ∀ i, Complex.normSq (a (σ i)) = Complex.normSq (a i))
    (hb : ∀ σ : Equiv.Perm (Fin 14), ∀ i, Complex.normSq (b (σ i)) = Complex.normSq (b i))
    (ht : ∑ i, Complex.normSq (a i) = Real.pi) (i j : Fin 14) :
    Complex.normSq (b j) = Complex.normSq (a i) ↔
      ∑ k, Complex.normSq (b k) = Real.pi := by
  constructor
  · intro h
    refine Eq.trans (Finset.sum_congr rfl ?_) ht
    intro k _
    exact (ParticleSubstrate.HandoffAdmittance.closure_one_price
      (fun l => Complex.normSq (b l)) hb k j).trans (h.trans
      (ParticleSubstrate.HandoffAdmittance.closure_one_price
        (fun l => Complex.normSq (a l)) ha i k))
  · intro hh
    exact (HalfTurnAperture.equal_share_from_closure 14 (by decide)
      (fun l => Complex.normSq (b l)) hb hh j).trans
      (HalfTurnAperture.equal_share_from_closure 14 (by decide)
        (fun l => Complex.normSq (a l)) ha ht i).symm

end ParticleTransfer.ConductionRule
