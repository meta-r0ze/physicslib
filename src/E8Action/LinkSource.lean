import E8Action.LinkField
import E8Action.ResponseLaw

/-!
# How a charge makes light

`LinkField`: a record of light has two vectors `E` and `B` on the links, and without a source the part along the momentum never changes. So a charge must write there.

**A hop writes on its own link.** Let a charge `q` go from the place `x` to the place `x + d j`. Take `q` off `E` on the link between them, along the link, and do nothing else (`hop`).
* `hop_gauss`: then the divergence of `E` changes by exactly the change of the charge, at each place. **So if the law of Gauss holds once, it holds for ever**, for each way of the charge.
* `curl_gauss`: the law of light itself does not touch it.
* `wave_divergence`: the divergence here is the difference across a link. On a wave it is `2i Σ sin(Kⱼ/2) Eⱼ`. These are the numbers `sin kⱼ` of the step (`ForwardStep.turn`), with `k = K/2`. So the place of the record in the middle of a link and the half momentum of `CarrierPair` are one fact.

**The field that stays with a charge at rest.** When the charge has stopped, all that moves goes away. What is left stands still.
* `rest`: a field that stands still with the divergence `ρ` is `ρ p / p²`, for both vectors. There is no other one.
* `slope_divergence`, `lap_six`: the slope of a potential `φ` has the divergence `lap φ`, with `lap` that of `ResponseLaw`. **So the field at rest is the field of Coulomb that the repo already has**, exactly, on each lattice.

**One vector for all charges and axes.** The law treats `E` and `B` alike, so a hop could write any mix of them, and a different one for each axis.
* `one_direction`: a closed way of the charge must leave nothing that stands still. If it did, the links would keep a mark of each way for ever. **So the mix is the same for the three axes.**
* This mix is what we call electric. The other vector gets no source, so its divergence stays zero: there is no magnetic charge. `MaxwellLattice.no_magnetic_charge` says the same from the phases of the links.
* The choice is not neutral. A turn about a diagonal of space exchanges the three axes, and with it turns `β` and `side` by a third (`ForwardStep.mirror₀₁_five`). So the charge singles out a direction that the step alone does not have. Long waves do not see this.

**Premises.** A hop writes on its own link only, and along it. The size `q` for each hop is not derived here: it is the charge (`GaugeModes`, `ReferenceDirections.fixes_iff`) times the coupling of `E8Constants`.
**Long waves.** `curl_gauss`, `rest` and `one_direction` are for the step without its parts along `β` and `side`. With them a closed way leaves a mark that goes as the square of the momentum against the field of one hop (numerical, `tools/link_source.py`). What takes this mark away is open.
-/

noncomputable section
open Matrix Finset
namespace E8Action.LinkSource
open ConcreteFermion LinkField

/-! ## On the links -/

section links
variable {X : Type*} [AddCommGroup X] [DecidableEq X] (d : Fin 3 → X)

omit [DecidableEq X] in
/-- `E j x` is on the link from `x` to `x + d j`. What goes out of a place, less what comes in. -/
def divergence (E : Fin 3 → X → ℂ) (x : X) : ℂ := ∑ j, (E j x - E j (x - d j))

/-- A charge `q` goes from `x` to `x + d j`. -/
def hop (E : Fin 3 → X → ℂ) (q : ℂ) (j : Fin 3) (x : X) : Fin 3 → X → ℂ := fun i y => E i y - if i = j ∧ y = x then q else 0

/-- **The hop keeps the law of Gauss.** -/
theorem hop_gauss (E : Fin 3 → X → ℂ) (q : ℂ) (j : Fin 3) (x y : X) :
    divergence d (hop E q j x) y = divergence d E y + ((if y = x + d j then q else 0) - if y = x then q else 0) := by
  have s : ∑ i, ((if i = j ∧ y = x then q else 0) - if i = j ∧ y - d i = x then q else 0) = (if y = x then q else 0) - if y = x + d j then q else 0 := by
    rw [sum_eq_single j (fun i _ h => by simp [h]) (by simp)]
    simp [sub_eq_iff_eq_add]
  rw [divergence, divergence, ← neg_sub (if y = x then q else 0), ← s, ← sum_neg_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp only [hop]; ring

omit [DecidableEq X] in
/-- **The slope of a potential.** -/
theorem slope_divergence (φ : X → ℂ) (x : X) : divergence d (fun j x => φ x - φ (x + d j)) x = ∑ j, (2 * φ x - φ (x + d j) - φ (x - d j)) := by
  refine sum_congr rfl fun j _ => ?_
  simp only [sub_add_cancel]; ring

/-- **It is the response of `ResponseLaw`**, where the six neighbours are different places. -/
theorem lap_six [Fintype X] (six : Function.Injective fun a : Fin 3 × Bool => if a.2 then d a.1 else -d a.1) (φ : X → ℝ) (x : X) :
    ResponseLaw.lap (fun j => Equiv.addRight (d j)) φ x = ∑ j, (2 * φ x - φ (x + d j) - φ (x - d j)) := by
  classical
  set g : Fin 3 × Bool → X := fun a => x + if a.2 then d a.1 else -d a.1 with hg
  have inj : Function.Injective g := fun a b h => six (add_left_cancel h)
  have adj (y : X) : ResponseLaw.Adj (fun j => Equiv.addRight (d j)) x y ↔ y = x ∨ ∃ a, g a = y := by
    simp only [ResponseLaw.Adj, SplitUpdate.Near, Equiv.coe_addRight, Equiv.addRight_symm, hg, Prod.exists, Bool.exists_bool, Fin.exists_fin_succ]
    simp [eq_comm]
    tauto
  have z (y : X) (h : y ∉ univ.image g) : ResponseLaw.summand (fun j => Equiv.addRight (d j)) φ x y = 0 := by
    unfold ResponseLaw.summand ResponseLaw.w
    split_ifs with k
    · rcases (adj y).1 k with rfl | ⟨a, ha⟩
      · simp
      · exact absurd (mem_image.2 ⟨a, mem_univ _, ha⟩) h
    · simp
  rw [ResponseLaw.lap, ← sum_subset (subset_univ (univ.image g)) fun y _ h => z y h, sum_image inj.injOn, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  have one (a) : ResponseLaw.summand (fun j => Equiv.addRight (d j)) φ x (g a) = φ x - φ (g a) := by
    unfold ResponseLaw.summand ResponseLaw.w
    rw [ite_eq_left ((adj _).2 (.inr ⟨a, rfl⟩)), one_mul]
  rw [Fintype.sum_bool, one, one]
  simp only [hg, ite_true, Bool.false_eq_true, ite_false, ← sub_eq_add_neg]
  ring
end links

/-- **The divergence of a wave.** `ε j` is the size on the links along `j`, read at their middle. -/
theorem wave_divergence (K : Fin 3 → ℝ) (ε : Fin 3 → ℂ) (x : Fin 3 → ℤ) :
    divergence (fun j => Pi.single j (1 : ℤ)) (fun j y => ε j * Complex.exp (Complex.I * ((∑ i, K i * y i) + K j / 2 : ℝ))) x =
      2 * Complex.I * (∑ j, Complex.sin (K j / 2 : ℝ) * ε j) * Complex.exp (Complex.I * (∑ i, K i * x i : ℝ)) := by
  rw [divergence, mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  have e : ∑ i, K i * (((x - Pi.single j 1 : Fin 3 → ℤ) i : ℤ) : ℝ) = ∑ i, K i * (x i : ℝ) - K j := by
    simp [mul_sub, sum_sub_distrib, Pi.single_apply]
  rw [e, Complex.sin]
  have a : Complex.exp (Complex.I * ((∑ i, K i * (x i : ℝ)) + K j / 2 : ℝ)) = Complex.exp (Complex.I * (∑ i, K i * (x i : ℝ) : ℝ)) * Complex.exp ((K j / 2 : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have b : Complex.exp (Complex.I * ((∑ i, K i * (x i : ℝ)) - K j + K j / 2 : ℝ)) = Complex.exp (Complex.I * (∑ i, K i * (x i : ℝ) : ℝ)) * Complex.exp (-(K j / 2 : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [a, b]
  linear_combination ((ε j) * Complex.exp (Complex.I * (∑ i, K i * (x i : ℝ) : ℝ)) * (Complex.exp ((K j / 2 : ℝ) * Complex.I) - Complex.exp (-(K j / 2 : ℝ) * Complex.I))) * Complex.I_sq

/-! ## On a wave -/

theorem curl_gauss (p B : Fin 3 → ℂ) : p ⬝ᵥ crossProduct p B = 0 := by
  simp [crossProduct, dotProduct, Fin.sum_univ_three]; ring

theorem field_zero {E B : Fin 3 → ℂ} (h : field E B = 0) : E = 0 ∧ B = 0 := by
  rw [field_eq] at h
  have a := congrFun (congrFun h 0) 2
  have b := congrFun (congrFun h 0) 3
  have c := congrFun (congrFun h 1) 2
  have e := congrFun (congrFun h 2) 0
  have f := congrFun (congrFun h 2) 1
  have g := congrFun (congrFun h 3) 0
  simp at a b c e f g
  have I2 := Complex.I_sq
  constructor <;> (funext j; fin_cases j <;> simp)
  · linear_combination (b + c - f - g) / 4
  · linear_combination Complex.I * (b - c - f + g) / 4 + E 1 * I2
  · linear_combination (a - e) / 2
  · linear_combination Complex.I * (b + c + f + g) / 4 + B 0 * I2
  · linear_combination (-b + c - f + g) / 4
  · linear_combination Complex.I * (a + e) / 2 + B 2 * I2

theorem field_smul (c : ℂ) (E B : Fin 3 → ℂ) : c • field E B = field (c • E) (c • B) := by
  simp only [field, smul_sum, smul_add, smul_smul, Pi.smul_apply, smul_eq_mul]

theorem field_sub (E B E' B' : Fin 3 → ℂ) : field E B - field E' B' = field (E - E') (B - B') := by
  simp only [field, ← sum_sub_distrib, Pi.sub_apply, sub_smul]
  exact sum_congr rfl fun j _ => by abel

/-- **The field at rest.** What stands still is fixed by its divergence. -/
theorem rest {p E B : Fin 3 → ℂ} (hp : p ⬝ᵥ p ≠ 0) (still : along p * field E B = -(field E B * along p)) : E = ((p ⬝ᵥ E) / (p ⬝ᵥ p)) • p ∧ B = ((p ⬝ᵥ B) / (p ⬝ᵥ p)) • p := by
  have g := gauss p E B
  rw [still, neg_mul, sub_neg_eq_add, mul_assoc, along_square, mul_smul_comm, mul_one, ← two_smul ℂ] at g
  have h := smul_right_injective _ (two_ne_zero (α := ℂ)) g
  rw [field_smul, ← sub_eq_zero, field_sub] at h
  obtain ⟨a, b⟩ := field_zero h
  constructor
  · rw [div_eq_inv_mul, mul_smul, ← sub_eq_zero.1 a, smul_smul, inv_mul_cancel₀ hp, one_smul]
  · rw [div_eq_inv_mul, mul_smul, ← sub_eq_zero.1 b, smul_smul, inv_mul_cancel₀ hp, one_smul]

/-- **One mix for the three axes.** A hop along `j` writes `b j` on `E` and `c j` on `B`. The way of the charge puts `a j` on the links along `j`, and `p ⬝ a = 0` says that it is closed. If no closed way leaves a part that stands still, the mix is the same for each axis. -/
theorem one_direction {b c : Fin 3 → ℂ} (h : ∀ p a : Fin 3 → ℂ, p ⬝ᵥ a = 0 → (p ⬝ᵥ p) • field (a * b) (a * c) - along p * field (a * b) (a * c) * along p = 0) : ∀ i j, b i = b j ∧ c i = c j := by
  have k (p a : Fin 3 → ℂ) (o : p ⬝ᵥ a = 0) (i : Fin 3) (hi : p i ≠ 0) : p ⬝ᵥ (a * b) = 0 ∧ p ⬝ᵥ (a * c) = 0 := by
    have g := h p a o
    rw [gauss, smul_eq_zero_iff_right two_ne_zero] at g
    obtain ⟨u, v⟩ := field_zero g
    have u := congrFun u i
    have v := congrFun v i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero, hi, or_false] at u v
    exact ⟨u, v⟩
  obtain ⟨u, v⟩ := k ![1, 1, 0] ![1, -1, 0] (by simp) 0 (by simp)
  obtain ⟨u', v'⟩ := k ![0, 1, 1] ![0, 1, -1] (by simp) 1 (by simp)
  simp [dotProduct, Fin.sum_univ_three] at u v u' v'
  have b01 : b 0 = b 1 := by linear_combination u
  have b12 : b 1 = b 2 := by linear_combination u'
  have c01 : c 0 = c 1 := by linear_combination v
  have c12 : c 1 = c 2 := by linear_combination v'
  intro i j
  fin_cases i <;> fin_cases j <;> simp [b01, b12, c01, c12]

end E8Action.LinkSource
