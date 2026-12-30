import E8Action.FinitePolarization

/-! The finite periodic D₄ scalar-link response as a symmetric transverse tensor.
The tensor retains the same line-averaged vertex, contact and regulator.
Its overall physical normalization and transverse continuum coefficient
remain inputs to the comparison with the continuum shell. -/
noncomputable section
namespace E8Action.FinitePolarizationTensor
open Matrix Real D4Gauge LeadingLog PolarizationContact FinitePolarization

def basis (i : Fin 4) : Momentum := Pi.single i 1

lemma rk_basis (r : Fin 4 → Fin 3) (i : Fin 4) : rk r (basis i) = (vec r i : ℝ) := by
  simp [rk, basis, Pi.single_apply]

lemma leg_expand (a : ℝ) (k q u : Momentum) (side : ℝ) :
    leg a k q u side = ∑ i, u i * leg a k q (basis i) side := by
  unfold leg
  simp only [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  simp only [rk_basis]
  have hu : rk r u = ∑ i, (vec r i : ℝ) * u i := rfl
  rw [hu]
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma contact_expand (a : ℝ) (k q u v : Momentum) :
    contact a k q u v = ∑ i, u i * contact a k q (basis i) v := by
  unfold contact
  simp only [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  simp only [rk_basis]
  have hu : rk r u = ∑ i, (vec r i : ℝ) * u i := rfl
  rw [hu]
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-! ## The response on any grid of momenta -/

namespace OnGrid
variable {ι : Type*} [Fintype ι]

def response (kmap : ι → Momentum) (a m : ℝ) (q : Momentum) (u v : Momentum) : ℝ :=
  ∑ k : ι,
    (leg a (kmap k) q u 1 *
      leg a (kmap k) q v 1 /
      (denominator m a (kmap k) *
        denominator m a (kmap k + q)) -
      contact a (kmap k) q u v /
        denominator m a (kmap k))

theorem response_symmetric (kmap : ι → Momentum) (a m : ℝ) (q : Momentum) (u v : Momentum) :
    response kmap a m q u v = response kmap a m q v u := by
  unfold response
  apply Finset.sum_congr rfl
  intro k _
  have hc : contact a (kmap k) q u v =
      contact a (kmap k) q v u := by
    unfold contact
    apply congrArg (fun x : ℝ => x / 6)
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [hc]
  ring

theorem response_expand (kmap : ι → Momentum) (a m : ℝ) (q : Momentum) (u v : Momentum) :
    response kmap a m q u v = ∑ i, u i * response kmap a m q (basis i) v := by
  unfold response
  simp_rw [leg_expand a _ _ u, contact_expand a _ _ u]
  simp only [Finset.sum_mul, Finset.sum_div, Finset.sum_sub_distrib,
    Finset.mul_sum, mul_sub, mul_div_assoc, mul_assoc]
  congr 1 <;> apply Finset.sum_comm

def tensor (kmap : ι → Momentum) (a m : ℝ) (q : Momentum) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => response kmap a m q (basis i) (basis j)

/-- The matrix entries reconstruct the supplied response for every pair
of probe directions. -/
theorem response_tensor (kmap : ι → Momentum) (a m : ℝ) (q : Momentum) (u v : Momentum) :
    response kmap a m q u v = u ⬝ᵥ (tensor kmap a m q *ᵥ v) := by
  rw [response_expand]
  change (∑ i, u i * response kmap a m q (basis i) v) =
    ∑ i, u i * (∑ j, tensor kmap a m q i j * v j)
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [response_symmetric, response_expand]
  unfold tensor
  apply Finset.sum_congr rfl
  intro j _
  rw [response_symmetric]
  ring

theorem tensor_symmetric (kmap : ι → Momentum) (a m : ℝ) (q : Momentum) :
    (tensor kmap a m q).transpose = tensor kmap a m q := by
  ext i j
  exact response_symmetric kmap a m q _ _

theorem cancel (kmap : ι → Momentum) (shift : Equiv.Perm ι) {a m : ℝ}
    (ha : a ≠ 0) (hm : 0 < m) (q v : Momentum)
    (hs : ∀ k, symbol a (kmap k + q) = symbol a (kmap (shift k)))
    (hl : ∀ k, leg a (kmap k + q) q v (-1) = leg a (kmap (shift k)) q v (-1)) :
    response kmap a m q q v = 0 := by
  have hd (k) : denominator m a (kmap k + q) = denominator m a (kmap (shift k)) := by
    simp only [denominator, hs]
  have hn (k) := (denominator_pos hm a (kmap k)).ne'
  have ht (k) := regulated_routing ha (kmap k) q v (hn k) (by rw [hd]; exact hn _)
  unfold response
  simp_rw [ht]
  rw [Finset.sum_sub_distrib]
  simp_rw [← leg_reroute, hl, hd]
  exact sub_eq_zero.mpr (Equiv.sum_comp shift
    (fun k => leg a (kmap k) q v (-1) / denominator m a (kmap k))).symm

theorem left_transverse_of_cancel (kmap : ι → Momentum) {a m : ℝ} (q : Momentum)
    (h : ∀ v, response kmap a m q q v = 0) : q ᵥ* tensor kmap a m q = 0 := by
  ext j
  change (∑ i, q i * response kmap a m q (basis i) (basis j)) = 0
  rw [← response_expand]
  exact h _

theorem right_transverse_of_cancel (kmap : ι → Momentum) {a m : ℝ} (q : Momentum)
    (h : ∀ v, response kmap a m q q v = 0) : tensor kmap a m q *ᵥ q = 0 := by
  ext i
  change (∑ j, response kmap a m q (basis i) (basis j) * q j) = 0
  simp_rw [response_symmetric kmap a m q (basis i), mul_comm]
  exact congrFun (left_transverse_of_cancel kmap q h) i

theorem left_transverse (kmap : ι → Momentum) (shift : Equiv.Perm ι) {a m : ℝ}
    (ha : a ≠ 0) (hm : 0 < m) (q : Momentum)
    (hs : ∀ k, symbol a (kmap k + q) = symbol a (kmap (shift k)))
    (hl : ∀ k v, leg a (kmap k + q) q v (-1) = leg a (kmap (shift k)) q v (-1)) :
    q ᵥ* tensor kmap a m q = 0 :=
  left_transverse_of_cancel kmap q fun v => cancel kmap shift ha hm q v hs (fun k => hl k v)

theorem right_transverse (kmap : ι → Momentum) (shift : Equiv.Perm ι) {a m : ℝ}
    (ha : a ≠ 0) (hm : 0 < m) (q : Momentum)
    (hs : ∀ k, symbol a (kmap k + q) = symbol a (kmap (shift k)))
    (hl : ∀ k v, leg a (kmap k + q) q v (-1) = leg a (kmap (shift k)) q v (-1)) :
    tensor kmap a m q *ᵥ q = 0 :=
  right_transverse_of_cancel kmap q fun v => cancel kmap shift ha hm q v hs (fun k => hl k v)
end OnGrid

/-! ## The grid with the periods of the coordinates -/

def tensor (N : ℕ) [NeZero N] (a m : ℝ) (q : Grid N) : Matrix (Fin 4) (Fin 4) ℝ :=
  OnGrid.tensor (momentum N a) a m (momentum N a q)

theorem tensor_symmetric (N : ℕ) [NeZero N] (a m : ℝ) (q : Grid N) :
    (tensor N a m q).transpose = tensor N a m q := OnGrid.tensor_symmetric _ a m _

theorem left_transverse (N : ℕ) [NeZero N] {a m : ℝ} (ha : a ≠ 0) (hm : 0 < m)
    (q : Grid N) : momentum N a q ᵥ* tensor N a m q = 0 :=
  OnGrid.left_transverse_of_cancel _ _ fun v => finite_cancel N ha hm q v

theorem right_transverse (N : ℕ) [NeZero N] {a m : ℝ} (ha : a ≠ 0) (hm : 0 < m)
    (q : Grid N) : tensor N a m q *ᵥ momentum N a q = 0 :=
  OnGrid.right_transverse_of_cancel _ _ fun v => finite_cancel N ha hm q v

end E8Action.FinitePolarizationTensor
