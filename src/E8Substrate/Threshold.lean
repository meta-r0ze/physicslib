import E8Substrate.Splitting

/-!
# Twice the least cost is the tipping point

Why does every message of twice the least cost split for free? Read a message modulo 2. That is one bit for each of the 8 directions,
so there are 256 patterns.

* `full`: messages of cost at most `4` reach every pattern: `1 + 120 + 135 = 256`. None is left over.
* `downhill`: so a message `x` of cost more than `4` has a short message `y` with the same pattern. It splits into `(x + y)/2` and
  `(x - y)/2`, which together cost less than `x`.
* `can_split`, `releases`: a message can split without paying exactly from cost `4` on. It releases cost exactly above `4`, and then
  at least one minimum (`releases_minimum`).
* `to_minima`: every message comes apart into messages of the least cost, and together they cost no more than it did.

**Meetings.** Two messages of the least cost meet. The sum of the steps is kept, and two messages of the least cost come out. The angle
decides what can happen.
* `narrow`: at less than a right angle the same two messages come out.
* `right_angle`: at a right angle there are 7 ways, as for a message of cost `4`. This is the same event: the two join and split again.
* `wide`: at more than a right angle the two together cost less than before.
-/

noncomputable section
open Matrix
namespace E8Substrate.Threshold
open E8Unique Splitting

variable {A : Matrix (Fin 8) (Fin 8) ℤ}

open Classical in
/-- **Every pattern of 8 bits is reached by cost at most 4.** -/
theorem full (h : Hyp A) (x : Fin 8 → ℤ) : ∃ y, cls y = cls x ∧ B A y y ≤ 4 := by
  have h240 := ThetaE8.card_roots_eq_240 A h.pos h.even h.det
  have h2160 := card_norm_four A h.pos h.even h.det
  have hRf := finite_of_card h240 (by norm_num)
  have hFf := finite_of_card h2160 (by norm_num)
  set R := hRf.toFinset with hR
  set F := hFf.toFinset with hF
  have hRc : R.card = 240 := by rw [← h240, hR, ← Nat.card_eq_card_finite_toFinset]; rfl
  have hFc : F.card = 2160 := by rw [← h2160, hF, ← Nat.card_eq_card_finite_toFinset]; rfl
  have memR : ∀ z, z ∈ R ↔ B A z z = 2 := by intro z; simp [R, B]
  have memF : ∀ z, z ∈ F ↔ B A z z = 4 := by intro z; simp [F, B]
  have hCR : 120 ≤ (R.image cls).card := by
    have key := Finset.card_le_mul_card_image (f := cls) R 2 (fun c hc => by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hc
      calc (R.filter fun x => cls x = cls r).card ≤ ({r, -r} : Finset _).card :=
            Finset.card_le_card (fun x hx => by
              simp only [Finset.mem_filter] at hx
              rcases root_cls h ((memR x).1 hx.1) ((memR r).1 hr) hx.2 with e | e <;> simp [e])
        _ ≤ 2 := Finset.card_le_two)
    omega
  have hCF : 135 ≤ (F.image cls).card := by
    have key := Finset.card_le_mul_card_image (f := cls) F 16 (fun c hc => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hc
      rw [← class_card h ((memF v).1 hv), Nat.subtype_card (F.filter fun w => cls w = cls v) fun w => by
        rw [Finset.mem_filter, memF]])
    omega
  have hd : Disjoint (R.image cls) (F.image cls) := by
    refine Finset.disjoint_left.2 fun c h1 h2 => ?_
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨v, hv, e⟩ := Finset.mem_image.1 h2
    exact root_norm4_cls h ((memR r).1 hr) ((memF v).1 hv) e.symm
  have h0F : (0 : Fin 8 → ZMod 2) ∉ F.image cls := fun hc => by
    obtain ⟨v, hv, e⟩ := Finset.mem_image.1 hc
    exact norm4_cls_ne_zero h ((memF v).1 hv) e
  have h0R : (0 : Fin 8 → ZMod 2) ∉ R.image cls := fun hc => by
    obtain ⟨r, hr, e⟩ := Finset.mem_image.1 hc
    exact root_cls_ne_zero h ((memR r).1 hr) e
  have all : R.image cls ∪ F.image cls ∪ {0} = Finset.univ := by
    refine Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) ?_)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.2 (by simp [h0F, h0R])),
      Finset.card_union_of_disjoint hd, Finset.card_singleton]
    have : Fintype.card (Fin 8 → ZMod 2) = 256 := by simp
    omega
  have hx := Finset.mem_univ (cls x)
  rw [← all, Finset.mem_union, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_image] at hx
  rcases hx with (⟨y, hy, e⟩ | ⟨y, hy, e⟩) | e
  · exact ⟨y, e, by rw [(memR y).1 hy]; norm_num⟩
  · exact ⟨y, e, ((memF y).1 hy).le⟩
  · exact ⟨0, by rw [e]; ext; simp [cls], by simp [B]⟩

/-- **Downhill.** Above cost 4 a message splits into two that together cost less, at most `(cost + 4)/2`. -/
theorem downhill (h : Hyp A) {x : Fin 8 → ℤ} (hx : 4 < B A x x) :
    ∃ a b, a + b = x ∧ a ≠ 0 ∧ b ≠ 0 ∧ 2 * (B A a a + B A b b) ≤ B A x x + 4 := by
  obtain ⟨y, hy, h4⟩ := full h x
  obtain ⟨u, hu⟩ := exists_of_cls_eq hy.symm
  have q : 2 * (B A (y + u) (y + u) + B A u u) = B A x x + B A y y := by
    rw [hu, Q_add_two h, Q_add h]; ring
  refine ⟨y + u, u, by rw [hu]; ext i; simp; ring, fun e => ?_, fun e => ?_, by omega⟩
  · rw [eq_neg_of_add_eq_zero_right e, Q_neg] at q
    simp only [add_neg_cancel] at q
    simp [B] at q; simp only [B] at hx h4; omega
  · rw [e] at q hu
    simp only [smul_zero, add_zero] at hu
    rw [← hu] at h4; omega

/-- **A message can split without paying exactly from twice the least cost on.** -/
theorem can_split (h : Hyp A) (x : Fin 8 → ℤ) :
    (∃ a b, a + b = x ∧ a ≠ 0 ∧ b ≠ 0 ∧ B A a a + B A b b ≤ B A x x) ↔ 4 ≤ B A x x := by
  constructor
  · rintro ⟨a, b, -, ha, hb, e⟩
    have := least h ha
    have := least h hb
    omega
  · intro hx
    rcases hx.lt_or_eq with hx | hx
    · obtain ⟨a, b, e, ha, hb, q⟩ := downhill h hx
      exact ⟨a, b, e, ha, hb, by omega⟩
    · have c := halves_card h hx.symm
      have : Nonempty {a // Half A x a} := (Nat.card_pos_iff.1 (by rw [c]; norm_num)).1
      obtain ⟨a, h1, h2⟩ := this
      exact ⟨a, x - a, by abel, fun e => by rw [e] at h1; simp [B] at h1, fun e => by rw [e] at h2; simp [B] at h2, by omega⟩

/-- **It releases cost exactly above twice the least cost.** -/
theorem releases (h : Hyp A) (x : Fin 8 → ℤ) :
    (∃ a b, a + b = x ∧ a ≠ 0 ∧ b ≠ 0 ∧ B A a a + B A b b < B A x x) ↔ 4 < B A x x := by
  constructor
  · rintro ⟨a, b, -, ha, hb, e⟩
    have := least h ha
    have := least h hb
    omega
  · intro hx
    obtain ⟨a, b, e, ha, hb, q⟩ := downhill h hx
    exact ⟨a, b, e, ha, hb, by omega⟩

/-- What it releases is at least one minimum. -/
theorem releases_minimum (h : Hyp A) {x : Fin 8 → ℤ} (hx : 4 < B A x x) :
    ∃ a b, a + b = x ∧ a ≠ 0 ∧ b ≠ 0 ∧ B A a a + B A b b + 2 ≤ B A x x := by
  obtain ⟨a, b, e, ha, hb, q⟩ := (releases h x).2 hx
  obtain ⟨i, hi⟩ := Q_even h a
  obtain ⟨j, hj⟩ := Q_even h b
  obtain ⟨k, hk⟩ := Q_even h x
  exact ⟨a, b, e, ha, hb, by omega⟩

/-- **Every message comes apart into minima**, and they cost no more together. -/
theorem to_minima (h : Hyp A) (x : Fin 8 → ℤ) :
    ∃ L : List (Fin 8 → ℤ), (∀ r ∈ L, B A r r = 2) ∧ L.sum = x ∧ 2 * (L.length : ℤ) ≤ B A x x := by
  induction n : (B A x x).toNat using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    subst n
    have h0 := Q_nonneg h x
    by_cases hx : 4 ≤ B A x x
    · obtain ⟨a, b, e, ha, hb, q⟩ := (can_split h x).2 hx
      have la := least h ha
      have lb := least h hb
      obtain ⟨L, h1, h2, h3⟩ := ih _ (by omega) a rfl
      obtain ⟨M, h4, h5, h6⟩ := ih _ (by omega) b rfl
      refine ⟨L ++ M, fun r hr => (List.mem_append.1 hr).elim (h1 r) (h4 r), by rw [List.sum_append, h2, h5, e], ?_⟩
      rw [List.length_append]; push_cast; omega
    · obtain ⟨k, hk⟩ := Q_even h x
      rcases (show B A x x = 0 ∨ B A x x = 2 by omega) with e | e
      · exact ⟨[], by simp, by simp [Q_eq_zero h e], by simp [e]⟩
      · exact ⟨[x], by simpa using e, by simp, by simp [e]⟩

/-! ## Meetings of two minima -/

variable {a p c : Fin 8 → ℤ}

/-- **A narrow meeting changes nothing.** At less than a right angle the same two messages come out. -/
theorem narrow (h : Hyp A) (ha : B A a a = 2) (hp : B A p p = 2) (hap : 0 < B A a p) (hc : B A c c = 2)
    (hd : B A (a + p - c) (a + p - c) = 2) : c = a ∨ c = p := by
  rw [Q_sub h, Q_add h, B_add_left, B_comm h a c, B_comm h p c] at hd
  have h1 := Q_sub h c a
  have h2 := Q_sub h c p
  have n1 := Q_nonneg h (c - a)
  have n2 := Q_nonneg h (c - p)
  rcases (show B A c a = 2 ∨ B A c p = 2 by omega) with e | e
  · exact .inl (sub_eq_zero.1 (Q_eq_zero h (by omega)))
  · exact .inr (sub_eq_zero.1 (Q_eq_zero h (by omega)))

/-- **A meeting at a right angle is a message of twice the least cost.** So it has 14 outcomes for one message, which are 7 pairs. -/
theorem right_angle (h : Hyp A) (ha : B A a a = 2) (hp : B A p p = 2) (hap : B A a p = 0) :
    B A (a + p) (a + p) = 4 ∧ Half A (a + p) a ∧ Nat.card {c // Half A (a + p) c} = 14 := by
  have e : B A (a + p) (a + p) = 4 := by rw [Q_add h]; omega
  exact ⟨e, ⟨ha, by rw [add_sub_cancel_left]; exact hp⟩, halves_card h e⟩

/-- **A wide meeting goes downhill.** The sum costs at most one minimum. -/
theorem wide (h : Hyp A) (ha : B A a a = 2) (hp : B A p p = 2) (hap : B A a p < 0) : B A (a + p) (a + p) ≤ 2 := by
  rw [Q_add h]; omega

end E8Substrate.Threshold
