import E8Action.Link.PortPrice

/-!
# The six reflections with a dynamical link

Use the pulse, then the hop of JointStep, then the free link factors of WholeRate.
The order is a choice. The obstruction below covers any following link evolution
preserving axis totals, including the electric phase and square shifts.
It concerns additive unwrapped bills with bounded remaining terms on a fixed box.
It does not exclude a dressed conserved observable or a field-dependent coin.
-/
noncomputable section
namespace E8Action.PulseBalance
open Matrix JointStep PortWorld PortPrice PortRegister

/-- No spectator beyond the direction. -/
def gate (t : ℝ) := kroneckerMap (· * ·)
  (NormedSpace.exp (-(Complex.I * t) • PortCoin.gram)) (1 : Matrix Unit Unit ℂ)

theorem unitary (t : ℝ) : (gate t)ᴴ * gate t = 1 := by
  have h := (PortCoin.angles (-(6*t)) (-(2*t))).1
  push_cast at h
  rw [show Complex.I * -(6 * (t : ℂ)) = -(6 * Complex.I * t) by ring,
      show Complex.I * -(2 * (t : ℂ)) = -(2 * Complex.I * t) by ring] at h
  unfold gate
  rw [PortCoin.pulse, conjTranspose_kronecker, ← mul_kronecker_mul,
    conjTranspose_one, Matrix.one_mul, h, one_kronecker_one]

variable {X : Type} [AddCommGroup X] [Fintype X] [DecidableEq X] (d : Fin 3 → X)

omit [Fintype X] in
/-- The current writes on the links in the same step that transports the charge. -/
theorem reversible (t : ℝ) (ψ : All X Unit → ℂ) :
    weight (joint d (gate t) ψ) = weight ψ ∧
    JointStep.coin (gate t)ᴴ (fun s => joint d (gate t) ψ (swap d s)) = ψ :=
  ⟨joint_norm d (unitary t) ψ, joint_back d (unitary t) ψ⟩

/-- WholeRate's electric factor in the integer basis, then the square
evolution K. Its inverse L must act first on the way back. -/
theorem priced_back (t q : ℝ) (ψ : All X Unit → ℂ)
    (K L : (Charge X → ℂ) → Charge X → ℂ) (back : Function.LeftInverse L K) :
    let P := fun a : Charge X => ∏ j, ∏ x, WholeRate.price q (a.1.2 j x)
    let out := K (tick d (NormedSpace.exp (-(Complex.I * t) • PortCoin.gram))
      P (fun a => ψ (bare a)))
    JointStep.coin (gate t)ᴴ (fun s =>
      let a := bare.symm (swap d s)
      L out a / P a) = ψ := by
  intro P out
  have nz (a : Charge X) : P a ≠ 0 := by
    simp [P, WholeRate.price, Finset.prod_ne_zero_iff, Complex.exp_ne_zero]
  refine Eq.trans ?_ (reversible d t ψ).2
  congr 1
  funext s
  dsimp only [out]
  rw [back _]
  simp only [tick, tickAt, Equiv.apply_symm_apply]
  rw [mul_div_cancel_left₀ _ (nz _)]
  rfl

/-- Every outgoing basis state has an incoming state on a single place and flux.
This is a choice of initial state, with no change to the coin. -/
theorem focused (t : ℝ) (b : X × (Fin 3 → X → ℤ)) (a : Way) :
    ∃ ψ : All X Unit → ℂ, (∀ s, ψ s ≠ 0 → s.1 = b) ∧
      joint d (gate t) ψ = fun s => if s = swap d (b,(a,())) then 1 else 0 := by
  let δ : All X Unit → ℂ := fun s => if s = (b,(a,())) then 1 else 0
  refine ⟨JointStep.coin (gate t)ᴴ δ, ?_, ?_⟩
  · intro s h
    by_contra ne
    apply h
    have z : (fun c => δ (s.1,c)) = 0 := by funext c; simp [δ, ne]
    unfold JointStep.coin
    rw [z, mulVec_zero]
    rfl
  · funext s
    have e : swap d s = (b,(a,())) ↔ s = swap d (b,(a,())) :=
      ⟨fun h => by rw [← h, swap_swap], fun h => by rw [h, swap_swap]⟩
    change ((gate t) *ᵥ ((gate t)ᴴ *ᵥ fun c => δ ((swap d s).1,c))) (swap d s).2 = _
    rw [mulVec_mulVec, mul_eq_one_comm.1 (unitary t), one_mulVec]
    change δ (swap d s) = _
    simp only [δ, e]

/-- Uniform flux is invisible to Gauss. A negative hop increases its total.
Even after arbitrary square shifts every output has gained at least 2N
in squared link units. Multiply by q/2 to read the electric bill. -/
theorem excess (N : ℕ) (x : X) :
    let m : Fin 3 → X → ℤ := fun j _ => if j = 0 then N else 0
    let s : Charge X := ((x,m),(0,false))
    (∀ y, WholeRate.out d m y = 0) ∧
    ∀ r : Charge X, net r 0 = net (straight d s) 0 →
      load s + 2 * (N : ℝ) < load r := by
  intro m s
  refine ⟨fun y => by simp [WholeRate.out, m], ?_⟩
  intro r hr
  have h := net_go d (0,false) (x,m) 0
  have e : net r 0 = (Fintype.card X : ℤ) * N + 1 := by
    rw [hr]
    change (∑ y, (go d (0,false) (x,m)).2 0 y) = _
    rw [h]
    simp [m]
  have b := net_bill r 0
  rw [e] at b
  push_cast at b
  have l : load s = (Fintype.card X : ℝ) * (N : ℝ)^2 := by
    simp [load, s, m]
  rw [l]
  by_contra! bad
  have p := mul_le_mul_of_nonneg_left bad (Nat.cast_nonneg (α := ℝ) (Fintype.card X))
  nlinarith

/-- Even allowing the rest of the bill to change by B, a closed input defeats
exact balance. K may redistribute weight arbitrarily by square shifts.
The bound is pointwise on output support, hence also bounds any normalized mean. -/
theorem no_balance (t : ℝ) {q : ℝ} (hq : 0 < q) (B : ℝ)
    (K : (Charge X → ℂ) → Charge X → ℂ) (quiet : Quiet K)
    (inj : Function.Injective K) (zero : K 0 = 0) :
    ∃ (s : Charge X) (ψ : All X Unit → ℂ),
      (∀ y, WholeRate.out d s.1.2 y = 0) ∧
      (∀ r, ψ r ≠ 0 → r.1 = s.1) ∧
      weight ψ ≠ 0 ∧
      K (fun a => joint d (gate t) ψ (bare a)) ≠ 0 ∧
      ∀ r, K (fun a => joint d (gate t) ψ (bare a)) r ≠ 0 →
        q / 2 * load s + B < q / 2 * load r := by
  obtain ⟨N, hn⟩ := exists_nat_gt (B / q)
  let m : Fin 3 → X → ℤ := fun j _ => if j = 0 then N else 0
  let s : Charge X := ((0,m),(0,false))
  obtain ⟨ψ, inside, hit⟩ := focused d t s.1 s.2
  obtain ⟨gauss, bound⟩ := excess d N (0 : X)
  refine ⟨s, ψ, gauss, inside, ?_, ?_, ?_⟩
  · rw [← (reversible d t ψ).1, hit]
    simp [weight]
  · intro h
    have eq := inj (h.trans zero.symm)
    have v := congrFun eq (bare.symm (swap d (s.1,(s.2,()))))
    simp [hit] at v
  · intro r hr
    obtain ⟨a, ha, _, _, e⟩ := quiet _ r hr
    rw [hit] at ha
    have he : bare a = swap d (s.1,(s.2,())) := by
      by_contra h
      simp [h] at ha
    have eq : net r 0 = net (straight d s) 0 := by
      rw [← e 0]
      exact congrArg (fun b : All X Unit => ∑ y, b.1.2 0 y) he
    have h : load s + 2 * (N : ℝ) < load r := bound r eq
    nlinarith [(div_lt_iff₀ hq).mp hn, mul_lt_mul_of_pos_left h hq]

omit [AddCommGroup X] [DecidableEq X] in
/-- In the neutral half-filled extension, send the three negative ports at
each site. Every link then gains one. Any subsequent square shifts leave
at least this much squared flux. This bound needs only the final totals. -/
theorem filled_floor (N : ℤ) (r : Fin 3 → X → ℤ)
    (tot : ∀ j, ∑ x, r j x = (Fintype.card X : ℤ) * (N+1)) :
    3 * (Fintype.card X : ℤ) * (N+1)^2 ≤ bill r := by
  have h (j : Fin 3) : (Fintype.card X : ℤ) * (N+1)^2 ≤ ∑ x, r j x ^ 2 := by
    have e : 0 ≤ ∑ x, (r j x - (N+1))^2 :=
      Finset.sum_nonneg fun x _ => sq_nonneg _
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, tot] at e
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e
    linarith
  simpa [bill, mul_assoc] using
    (Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j))

/-- A full turn is distinguishable by an exactly conserved unwrapped bill.
The eigenvalue equations on the two sides include all link and matter work. -/
theorem full_turn_zero {ι : Type*} [Fintype ι] (H U : Matrix ι ι ℂ)
    (bra ket : ι → ℂ) (E : ℝ) (comm : H * U = U * H)
    (initial : H *ᵥ ket = (E : ℂ) • ket)
    (final : bra ᵥ* H = ((E + 2 * Real.pi : ℝ) : ℂ) • bra) :
    bra ⬝ᵥ (U *ᵥ ket) = 0 := by
  have h := congrArg (fun M : Matrix ι ι ℂ => bra ⬝ᵥ (M *ᵥ ket)) comm
  change bra ⬝ᵥ ((H * U) *ᵥ ket) = bra ⬝ᵥ ((U * H) *ᵥ ket) at h
  rw [← mulVec_mulVec, ← mulVec_mulVec, initial, mulVec_smul, dotProduct_smul,
      dotProduct_mulVec, final, smul_dotProduct] at h
  push_cast at h
  apply (mul_eq_zero.mp (show (2 * (Real.pi : ℂ)) * (bra ⬝ᵥ (U *ᵥ ket)) = 0 by
    linear_combination h)).resolve_left
  exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

end E8Action.PulseBalance
