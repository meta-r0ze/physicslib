import E8Action.PairSubRecord
import HadronSubstrate.Units

/-!
# A spin flip costs one line because an exchange reverses a sign

Two prices were both called "one colour return". Restoring a coloured channel costs one payload
refresh, `η = 171/172` of an electron unit (E8Constants `RequirementComplement.colour_requirement`). A
spin flip costs a whole line, `πΔ` units, about 136 times as much. So the flip is not restoration work.
It is phase.

A reversible exchange of two spins is the swap up to a sign. A spin-0 pair holds no orientation
(E8Action `PairSpin`), so the exchange has nothing to change and must return it. That fixes the sign,
and the same exchange then multiplies every aligned pair by `-1` (`exchange_sign`). The rule does not
read colour, and it is the same for two quarks and for a quark and an antiquark.

On one line the phase `-1` is exactly `π` (`reversal_phase`), the most a line can turn in a tick. One
exchange per tick then costs one line per refresh for an aligned pair and nothing for a spin-0 pair
(`exchange_refresh`).

* `flip_price`: with one such exchange per valid colour return, a flip costs `3` lines in a baryon and
  `9` in a meson. This is `PairSubRecord.flipPrice` for light parts, with no product law assumed.
* `spin_blind_phase`: a gate that does not read spin has one phase for both spins, so an orientation
  reversed once costs `π`, not `π` for each spin.

Premise (exchange cadence): the binding performs one exchange per tick on each valid colour return. Not
covered: the factor `rᵢ rⱼ` for unequal parts, and the zero point. `PairSubRecord.unitPrice` credits a
spin-0 pair, while this counts it as zero. The two agree on every difference within one flavour content.
-/
noncomputable section
namespace HadronAction.ExchangePhase
open E8Action.PairSubRecord HadronSubstrate.Units E8Substrate.E8Values

variable {Spin : Type*}

/-- Swap the spins of the two parts. -/
def swap (ψ : Spin × Spin → ℂ) : Spin × Spin → ℂ := fun x => ψ (x.2, x.1)

/-- **The spin-0 pair fixes the exchange.** If an exchange is the swap up to a factor and it returns
one nonzero spin-0 (antisymmetric) pair, the factor is `-1`. It then reverses the sign of every aligned
(symmetric) pair. -/
theorem exchange_sign (factor : ℂ) (zero : Spin × Spin → ℂ) (hne : zero ≠ 0)
    (hanti : swap zero = -zero) (hreturn : factor • swap zero = zero) :
    factor = -1 ∧ ∀ aligned : Spin × Spin → ℂ, swap aligned = aligned →
      factor • swap aligned = -aligned := by
  have hf : factor = -1 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
    have h := congrFun hreturn x
    rw [hanti] at h
    simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Pi.zero_apply] at h hx
    exact mul_right_cancel₀ hx (by linear_combination -h)
  refine ⟨hf, fun aligned h => ?_⟩
  rw [h, hf, neg_one_smul]

/-- **On one line a sign reversal is the phase `π`.** A line turns at most `π` in a tick
(E8Action `ModeRecord.single_line_iff`). -/
theorem reversal_phase (θ : ℝ) (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    Complex.exp ((-θ : ℝ) * Complex.I) = -1 ↔ θ = Real.pi := by
  constructor
  · intro h
    have hc := congrArg Complex.re h
    rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg, Complex.neg_re, Complex.one_re] at hc
    exact Real.injOn_cos ⟨h0, hπ⟩ ⟨Real.pi_pos.le, le_rfl⟩ (hc.trans Real.cos_pi.symm)
  · rintro rfl
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num

/-- A pair that returns to itself turns no phase. -/
theorem return_phase (θ : ℝ) (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    Complex.exp ((-θ : ℝ) * Complex.I) = 1 ↔ θ = 0 := by
  constructor
  · intro h
    have hc := congrArg Complex.re h
    rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg, Complex.one_re] at hc
    exact Real.injOn_cos ⟨h0, hπ⟩ ⟨le_rfl, Real.pi_pos.le⟩ (hc.trans Real.cos_zero.symm)
  · rintro rfl
    simp

/-- **One exchange per tick for a refresh**: one line for an aligned pair, nothing for a spin-0 pair. -/
theorem exchange_refresh (aligned zero : ℝ) (ha0 : 0 ≤ aligned) (haπ : aligned ≤ Real.pi)
    (hz0 : 0 ≤ zero) (hzπ : zero ≤ Real.pi)
    (ha : Complex.exp ((-aligned : ℝ) * Complex.I) = -1)
    (hz : Complex.exp ((-zero : ℝ) * Complex.I) = 1) :
    (Delta : ℝ) * aligned = line ∧ (Delta : ℝ) * zero = 0 := by
  rw [(reversal_phase aligned ha0 haπ).mp ha, (return_phase zero hz0 hzπ).mp hz]
  exact ⟨by unfold line; ring, mul_zero _⟩

/-- **The price of a light spin flip.** One exchange per tick on each valid colour return gives the
proposed `flipPrice` for equal parts: `3` lines in a baryon, `9` in a meson. -/
theorem flip_price (states : ℕ) (aligned zero : ℝ) (ha0 : 0 ≤ aligned) (haπ : aligned ≤ Real.pi)
    (hz0 : 0 ≤ zero) (hzπ : zero ≤ Real.pi)
    (ha : Complex.exp ((-aligned : ℝ) * Complex.I) = -1)
    (hz : Complex.exp ((-zero : ℝ) * Complex.I) = 1) :
    (states : ℝ) * ((Delta : ℝ) * aligned - (Delta : ℝ) * zero) = flipPrice states line 1 1 := by
  obtain ⟨h1, h2⟩ := exchange_refresh aligned zero ha0 haπ hz0 hzπ ha hz
  rw [h1, h2]
  unfold flipPrice
  ring

/-- **A gate that does not read spin has one phase for both spins.** -/
theorem spin_blind_phase {Orientation : Type*}
    (gate : (Orientation → ℂ) →ₗ[ℂ] (Orientation → ℂ)) (ψ : Orientation → ℂ) (phase : ℂ)
    (h : gate ψ = phase • ψ) (χ : Spin → ℂ) :
    (fun x : Orientation × Spin => gate (fun o => ψ o * χ x.2) x.1) =
      phase • fun x : Orientation × Spin => ψ x.1 * χ x.2 := by
  funext x
  have he : (fun o => ψ o * χ x.2) = χ x.2 • ψ := by
    funext o; simp [mul_comm]
  rw [he, map_smul, h]
  simp [mul_comm, mul_left_comm]

end HadronAction.ExchangePhase
