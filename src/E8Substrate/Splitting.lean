import E8Substrate.E8Unique

/-!
# Splitting a message into two

A message is a lattice vector. Its cost is its norm. The least cost is `2` (`least`).

* `free_iff`: a message splits into `a + b` at no cost exactly when `a` and `b` are at right angles.
* `minimum_whole`: a message of the least cost does not split for free. It costs at least one more minimum.
* `midpoint`: two halves of equal cost meet halfway along the message.
* `class_card`: the 2160 messages of cost `4` lie in 135 classes modulo `2L`, with 16 in each: eight lines at right angles.
* `halves_card`: so every message of cost `4` has exactly 14 halves. These are 7 splits into two minima, all of them free.
* `alike`: the 7 splits are alike. Any two halves are the same, or partners, or exchanged by a reflection of the lattice that
  leaves the message as it is.

Everything here holds for each even unimodular lattice of rank eight, which is E8.
-/

noncomputable section
open Matrix
namespace E8Substrate.Splitting
open E8Unique

variable {A : Matrix (Fin 8) (Fin 8) ℤ}

/-- **The least cost is 2.** -/
theorem least (h : Hyp A) {z : Fin 8 → ℤ} (hz : z ≠ 0) : 2 ≤ B A z z := by
  have h0 := Q_nonneg h z
  obtain ⟨k, hk⟩ := Q_even h z
  have : B A z z ≠ 0 := fun e => hz (Q_eq_zero h e)
  omega

/-- **Free means at right angles.** -/
theorem free_iff (h : Hyp A) (a b : Fin 8 → ℤ) : B A (a + b) (a + b) = B A a a + B A b b ↔ B A a b = 0 := by
  rw [Q_add h]; omega

/-- **The minimum stays whole**, unless one more minimum is paid. -/
theorem minimum_whole (h : Hyp A) {a b : Fin 8 → ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : B A (a + b) (a + b) = 2) :
    B A (a + b) (a + b) + 2 ≤ B A a a + B A b b := by
  have := least h ha
  have := least h hb
  omega

/-- **Halfway.** -/
theorem midpoint (h : Hyp A) {a b : Fin 8 → ℤ} (e : B A a a = B A b b) : 2 * B A a (a + b) = B A (a + b) (a + b) := by
  rw [Q_add h, B_add_right]; omega

/-- A half of `x`: a minimum whose rest is a minimum too. -/
def Half (A : Matrix (Fin 8) (Fin 8) ℤ) (x a : Fin 8 → ℤ) : Prop := B A a a = 2 ∧ B A (x - a) (x - a) = 2

theorem Q_sub (h : Hyp A) (x y : Fin 8 → ℤ) : B A (x - y) (x - y) = B A x x - 2 * B A x y + B A y y := by
  rw [sub_eq_add_neg, Q_add h, B_neg_right, Q_neg]; ring

theorem half_iff (h : Hyp A) {x a : Fin 8 → ℤ} (hx : B A x x = 4) : Half A x a ↔ B A a a = 2 ∧ B A x a = 2 := by
  rw [Half, Q_sub h]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

/-- The rest of a half is a half. -/
theorem Half.rest {x a : Fin 8 → ℤ} (ha : Half A x a) : Half A x (x - a) := ⟨ha.2, by rw [sub_sub_cancel]; exact ha.1⟩

/-- Nine vectors of cost 4 are not all at right angles. -/
theorem no_nine (col : Fin 9 → Fin 8 → ℤ) (hc : ∀ i j, B A (col i) (col j) = if i = j then 4 else 0) : False := by
  let P : Matrix (Fin 8) (Fin 9) ℚ := Matrix.of fun k i => (col i k : ℚ)
  have e : Pᵀ * (A.map (Int.cast : ℤ → ℚ) * P) = (4 : ℚ) • (1 : Matrix (Fin 9) (Fin 9) ℚ) := by
    ext i j
    have := congrArg (Int.cast : ℤ → ℚ) (hc i j)
    simp only [B, dotProduct, mulVec, Int.cast_sum, Int.cast_mul] at this
    simp only [Matrix.mul_apply, transpose_apply, P, Matrix.of_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, this]
    split_ifs <;> simp
  have r : ((4 : ℚ) • (1 : Matrix (Fin 9) (Fin 9) ℚ)).rank = 9 := by
    rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (by simp))]; simp
  have := (Matrix.rank_mul_le_left Pᵀ (A.map (Int.cast : ℤ → ℚ) * P)).trans (Matrix.rank_le_width Pᵀ)
  rw [e, r] at this
  omega

open Classical in
/-- **Sixteen in each class.** -/
theorem class_card (h : Hyp A) {x : Fin 8 → ℤ} (hx : B A x x = 4) :
    Nat.card {v : Fin 8 → ℤ // B A v v = 4 ∧ cls v = cls x} = 16 := by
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
  have big : ∀ c, (F.filter fun v => cls v = c).card ≤ 16 := by
    intro c
    by_contra hlt
    push Not at hlt
    set S := F.filter fun v => cls v = c with hS
    have memS : ∀ v, v ∈ S ↔ B A v v = 4 ∧ cls v = c := by intro v; rw [hS, Finset.mem_filter, memF]
    set Sp := S.filter fun v => toLex v < toLex (-v) with hSp
    have hle : S.card ≤ 2 * Sp.card := by
      have hs := Finset.card_filter_add_card_filter_not (s := S) (fun v => toLex v < toLex (-v))
      rw [← hSp] at hs
      have hneg : (S.filter fun v => ¬ toLex v < toLex (-v)).card ≤ Sp.card := by
        refine Finset.card_le_card_of_injOn (fun v => -v) (fun v hv => ?_) (fun a _ b _ e => neg_injective e)
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hv
        obtain ⟨hvS, hl⟩ := hv
        have hv' := (memS v).1 hvS
        simp only [hSp, Finset.coe_filter, Set.mem_ofPred_eq, neg_neg]
        refine ⟨(memS _).2 ⟨by rw [Q_neg]; exact hv'.1, by rw [cls_neg]; exact hv'.2⟩, ?_⟩
        refine lt_of_le_of_ne (not_lt.1 hl) fun e => ?_
        have h0 : v = 0 := by
          ext i; have := congrFun (toLex.injective e) i
          simp only [Pi.neg_apply] at this
          simp only [Pi.zero_apply]; omega
        rw [h0] at hv'; simp [B] at hv'
      omega
    obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq (show 9 ≤ Sp.card by omega)
    let e : t ≃ Fin 9 := Finset.equivFinOfCardEq htc
    have hm (i) : (e.symm i : Fin 8 → ℤ) ∈ Sp := ht (e.symm i).2
    have hm' (i) := (memS _).1 (Finset.mem_filter.1 (hm i)).1
    have hl (i) := (Finset.mem_filter.1 (hm i)).2
    refine no_nine (A := A) (fun i => (e.symm i : Fin 8 → ℤ)) fun i j => ?_
    split_ifs with hij
    · subst hij; exact (hm' i).1
    · rcases norm4_cls h (hm' i).1 (hm' j).1 ((hm' i).2.trans (hm' j).2.symm) with h1 | h1 | h1
      · exact absurd (e.symm.injective (Subtype.ext h1)) hij
      · have a := hl i
        have b := hl j
        rw [h1, neg_neg] at a
        exact absurd (a.trans b) (lt_irrefl _)
      · exact h1
  have few : (F.image cls).card ≤ 135 := by
    have hCR : 120 ≤ (R.image cls).card := by
      have key := Finset.card_le_mul_card_image (f := cls) R 2 (fun c hc => by
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hc
        calc (R.filter fun x => cls x = cls r).card ≤ ({r, -r} : Finset _).card :=
              Finset.card_le_card (fun x hx => by
                simp only [Finset.mem_filter] at hx
                rcases root_cls h ((memR x).1 hx.1) ((memR r).1 hr) hx.2 with e | e <;> simp [e])
          _ ≤ 2 := Finset.card_le_two)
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
    have hu : (R.image cls ∪ F.image cls ∪ {0}).card ≤ 256 := by
      calc _ ≤ Fintype.card (Fin 8 → ZMod 2) := Finset.card_le_univ _
        _ = 256 := by simp
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.2 (by simp [h0F, h0R])),
      Finset.card_union_of_disjoint hd, Finset.card_singleton] at hu
    omega
  have total := Finset.card_eq_sum_card_image cls F
  have hxF : cls x ∈ F.image cls := Finset.mem_image_of_mem _ ((memF x).2 hx)
  have rest : ∑ c ∈ (F.image cls).erase (cls x), (F.filter fun v => cls v = c).card ≤ 134 * 16 := by
    refine (Finset.sum_le_card_nsmul _ _ 16 fun c _ => big c).trans ?_
    rw [Finset.card_erase_of_mem hxF, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [← Finset.add_sum_erase _ _ hxF, hFc] at total
  have := big (cls x)
  rw [Nat.subtype_card (F.filter fun v => cls v = cls x) fun v => by rw [Finset.mem_filter, memF]]
  omega

open Classical in
/-- **Fourteen halves**, so seven splits. -/
theorem halves_card (h : Hyp A) {x : Fin 8 → ℤ} (hx : B A x x = 4) : Nat.card {a : Fin 8 → ℤ // Half A x a} = 14 := by
  have h16 := class_card h hx
  have hf : ({v | B A v v = 4 ∧ cls v = cls x} : Set (Fin 8 → ℤ)).Finite := finite_of_card h16 (by norm_num)
  set S := hf.toFinset with hS
  have memS : ∀ v, v ∈ S ↔ B A v v = 4 ∧ cls v = cls x := by intro v; simp [hS]
  have cS : S.card = 16 := by rw [← h16, Nat.subtype_card S memS]
  have hne : x ≠ -x := fun e => by
    have h0 : x = 0 := by
      ext i; have := congrFun e i
      simp only [Pi.neg_apply] at this
      simp only [Pi.zero_apply]; omega
    rw [h0] at hx; simp [B] at hx
  have c14 : ((S.erase x).erase (-x)).card = 14 := by
    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem ((memS x).2 ⟨hx, rfl⟩), cS]
    exact Finset.mem_erase.2 ⟨hne.symm, (memS _).2 ⟨by rw [Q_neg]; exact hx, cls_neg x⟩⟩
  let g : (Fin 8 → ℤ) → Fin 8 → ℤ := fun a => (2 : ℤ) • a - x
  have key (a) : Half A x a ↔ g a ∈ (S.erase x).erase (-x) := by
    have q : B A (g a) (g a) = 4 * B A a a - 4 * B A x a + 4 := by
      simp only [g]
      rw [Q_sub h, B_smul_left, B_smul_right, B_smul_left, B_comm h a x, hx]; ring
    have c : cls (g a) = cls x := by
      ext i
      simp only [cls, g, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_sub, ZMod.neg_eq_self_mod_two]
    rw [Finset.mem_erase, Finset.mem_erase, memS, half_iff h hx]
    have e1 : g a = -x ↔ a = 0 := by
      constructor
      · intro e; ext i; have := congrFun e i
        simp only [g, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at this
        simp only [Pi.zero_apply]; omega
      · rintro rfl; simp [g]
    have e2 : g a = x ↔ a = x := by
      constructor
      · intro e; ext i; have := congrFun e i
        simp only [g, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
        omega
      · rintro rfl; simp only [g]; ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun e => ?_, fun e => ?_, by rw [q]; omega, c⟩
      · rw [e1.1 e] at h1; simp [B] at h1
      · rw [e2.1 e] at h1; omega
    · rintro ⟨h1, h2, h3, -⟩
      have a0 : a ≠ 0 := fun e => h1 (e1.2 e)
      have ax : x - a ≠ 0 := fun e => h2 (e2.2 (sub_eq_zero.1 e).symm)
      have p1 := least h a0
      have p2 := least h ax
      rw [Q_sub h] at p2
      rw [q] at h3
      omega
  have inj : Function.Injective g := fun a b e => by
    ext i; have := congrFun e i
    simp only [g, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
    omega
  have sur : ∀ v ∈ (S.erase x).erase (-x), ∃ a, g a = v := fun v hv => by
    obtain ⟨u, hu⟩ := exists_of_cls_eq ((memS v).1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv))).2
    refine ⟨x + u, ?_⟩
    rw [hu]; ext i; simp only [g, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  have : Nat.card {a : Fin 8 → ℤ // Half A x a} = Nat.card {v // v ∈ (S.erase x).erase (-x)} :=
    Nat.card_congr (Equiv.ofBijective (fun a => ⟨g a.1, (key a.1).1 a.2⟩)
      ⟨fun a b e => Subtype.ext (inj (congrArg Subtype.val e)), fun ⟨v, hv⟩ => by
        obtain ⟨a, rfl⟩ := sur v hv
        exact ⟨⟨a, (key a).2 hv⟩, rfl⟩⟩)
  rw [this, Nat.card_eq_fintype_card, Fintype.card_coe, c14]

/-- The reflection of the lattice in the root `r`. -/
def flip (A : Matrix (Fin 8) (Fin 8) ℤ) (r y : Fin 8 → ℤ) : Fin 8 → ℤ := y - B A y r • r

/-- A reflection done twice does nothing. -/
theorem flip_twice {r : Fin 8 → ℤ} (hr : B A r r = 2) (y : Fin 8 → ℤ) : flip A r (flip A r y) = y := by
  simp only [Splitting.flip, sub_eq_add_neg, B_add_left, B_neg_left, B_smul_left, hr]
  ext i; simp; ring

/-- A reflection keeps every cost and every angle. -/
theorem flip_keeps (h : Hyp A) {r : Fin 8 → ℤ} (hr : B A r r = 2) (y z : Fin 8 → ℤ) :
    B A (flip A r y) (flip A r z) = B A y z := by
  simp only [flip, sub_eq_add_neg, B_add_left, B_add_right, B_neg_left, B_neg_right, B_smul_left, B_smul_right, hr,
    B_comm h r z]
  ring

/-- **The splits are alike.** -/
theorem alike (h : Hyp A) {x a c : Fin 8 → ℤ} (hx : B A x x = 4) (ha : Half A x a) (hc : Half A x c) :
    a = c ∨ a + c = x ∨ ∃ r, B A r r = 2 ∧ flip A r x = x ∧ flip A r a = c := by
  obtain ⟨ha1, ha2⟩ := (half_iff h hx).1 ha
  obtain ⟨hc1, hc2⟩ := (half_iff h hx).1 hc
  have d := Q_sub h a c
  have s : B A (a + c - x) (a + c - x) = 2 * B A a c := by
    rw [Q_sub h, Q_add h, B_add_left, B_comm h a x, B_comm h c x]; omega
  have hd := Q_nonneg h (a - c)
  have hs := Q_nonneg h (a + c - x)
  rcases (show B A a c = 2 ∨ B A a c = 0 ∨ B A a c = 1 by omega) with e | e | e
  · exact .inl (sub_eq_zero.1 (Q_eq_zero h (by omega)))
  · exact .inr (.inl (sub_eq_zero.1 (Q_eq_zero h (by omega))))
  · refine .inr (.inr ⟨a - c, by omega, ?_, ?_⟩)
    · rw [flip, sub_eq_add_neg a c, B_add_right, B_neg_right, ha2, hc2]; simp
    · rw [flip, sub_eq_add_neg a c, B_add_right, B_neg_right, ha1, e]
      ext i; simp

end E8Substrate.Splitting
