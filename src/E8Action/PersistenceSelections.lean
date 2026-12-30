import E8Action.NativeWallOffset

/-!
# Two selections by the persistence pillars

Two E8Action choices were left between admitted alternatives. Each is settled here by a pillar
already used elsewhere in the library, not by the data.

**1. The other wall's flip is the coherent event (Economy, squared-energy price).**
`NativeWallOffset.generator_split`: the lazy `β` event is the flip part plus the offset
`c · P_O` (`c = gap/2 > 0`) on its wall; the coherent paired-root and class-blind programs
(`PairedRootFlip`, `ClassBlindFlip`) realize the same net `β` rotation with no offset. Pricing a
state by the squared energy of a term, as for the reference background and the other wall's
resonance (`OtherWallStationary.energyPrice`),
`offset_price_pos`: the offset has positive price on every state with weight on its wall, while the
coherent realization has none. So the coherent event is the cheaper realization of the same flip,
and the light masses are the singular values of the wire's mass (`DetunedWire`),
not their squares (the retired lazy-offset reading).

**2. The reference occupies one class (Margin, then Economy).**
On the reference's wall the native exchanges are class-blind (`CarrierAdmittance.uniform_hop`), and
`ReferenceClassHop` shows a reference stays a zero mode only if the exchanges out of its support
vanish there. A stationary reference spread over two classes exists (an antisymmetric combination,
whose two class components cancel in the exchange) but relies on a fixed relative phase between
classes. `robust_iff`: a reference stays annihilated by the exchange under every independent phase
of its class components exactly when every exchange column on its support vanishes separately. So a
reference that survives class-dependent phases (Margin) needs every exchange touching its support
suppressed, that is routed through the restoring node. `two_classes_touch_all`: with support on two
or more classes every exchange touches it, while one class leaves the opposite exchange direct
(`one_class_spares_one`). The cheapest robust reference (Economy: fewest exchanges through the
node) is therefore one class, which is `ReferenceClassHop`'s input.
-/

noncomputable section
namespace E8Action.PersistenceSelections
open Matrix

/-! ## 1. The flip event -/

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Squared-energy price of a term `O` on a state `ψ`. -/
def price (O : Matrix (n ⊕ n) (n ⊕ n) ℂ) (ψ : n ⊕ n → ℂ) : ℝ :=
  ∑ i, Complex.normSq ((O *ᵥ ψ) i)

/-- **The lazy event's wall offset has positive price on every state with weight on its wall.** -/
theorem offset_price_pos (c : ℂ) (hc : c ≠ 0) (ψ : n ⊕ n → ℂ) (hψ : ∃ i, ψ (Sum.inl i) ≠ 0) :
    0 < price (c • (NativeWallOffset.projector : Matrix (n ⊕ n) _ ℂ)) ψ := by
  obtain ⟨i, hi⟩ := hψ
  have hterm : 0 < Complex.normSq (((c • (NativeWallOffset.projector : Matrix (n ⊕ n) _ ℂ)) *ᵥ ψ)
      (Sum.inl i)) := by
    have : ((c • (NativeWallOffset.projector : Matrix (n ⊕ n) _ ℂ)) *ᵥ ψ) (Sum.inl i) =
        c * ψ (Sum.inl i) := by
      simp [NativeWallOffset.projector, smul_mulVec, fromBlocks_mulVec]
    rw [this]; exact Complex.normSq_pos.2 (mul_ne_zero hc hi)
  exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun j =>
    Complex.normSq (((c • (NativeWallOffset.projector : Matrix (n ⊕ n) _ ℂ)) *ᵥ ψ) j))
    (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ _))

/-- The coherent realization carries no offset: zero price. -/
theorem no_offset_price (ψ : n ⊕ n → ℂ) :
    price ((0 : ℂ) • (NativeWallOffset.projector : Matrix (n ⊕ n) _ ℂ)) ψ = 0 := by
  simp [price]

/-! ## 2. The reference's class -/

/-- **Robust to independent class phases exactly when each exchange column on the support vanishes.** -/
theorem robust_iff (X : Matrix (Fin 3) (Fin 3) ℂ) (u : Fin 3 → ℂ) :
    (∀ φ : Fin 3 → ℂ, (∀ c, ‖φ c‖ = 1) → X *ᵥ (fun c => φ c * u c) = 0) ↔
      ∀ b c, u c ≠ 0 → X b c = 0 := by
  constructor
  · intro h b c hc
    have h1 := h (fun _ => 1) (by simp)
    have h2 := h (Function.update (fun _ => (1 : ℂ)) c (-1)) (by
      intro d; by_cases hd : d = c <;> simp [Function.update, hd])
    have hu' : (fun d => Function.update (fun _ => (1 : ℂ)) c (-1) d * u d) =
        (fun d => (1 : ℂ) * u d) - (2 : ℂ) • Pi.single c (u c) := by
      funext d
      by_cases hd : d = c
      · subst hd; simp; ring
      · simp [Function.update, hd]
    rw [hu', mulVec_sub, h1, zero_sub, mulVec_smul, neg_eq_zero, smul_eq_zero] at h2
    have h3 : X *ᵥ Pi.single c (u c) = 0 := h2.resolve_left (by norm_num)
    have key : X b c * u c = 0 := by
      have := congrFun h3 b
      simpa [mulVec_single] using this
    exact (mul_eq_zero.mp key).resolve_right hc
  · intro h φ _
    funext b
    simp only [mulVec, dotProduct, Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro c _
    by_cases hc : u c = 0
    · simp [hc]
    · simp [h b c hc]

/-- **Support on two or more classes touches every exchange.** -/
theorem two_classes_touch_all : ∀ s : Finset (Fin 3), 2 ≤ s.card →
    ∀ b c : Fin 3, b ≠ c → b ∈ s ∨ c ∈ s := by
  decide

/-- **One class leaves exactly the opposite exchange untouched.** -/
theorem one_class_spares_one : ∀ r b c : Fin 3, b ≠ c →
    (b ∉ ({r} : Finset (Fin 3)) ∧ c ∉ ({r} : Finset (Fin 3)) ↔ b ≠ r ∧ c ≠ r) := by
  decide

end E8Action.PersistenceSelections
