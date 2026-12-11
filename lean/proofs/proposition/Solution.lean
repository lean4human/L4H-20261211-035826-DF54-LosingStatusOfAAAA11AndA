import Target

private def position (a b c : ℕ) : List ℕ := [a, b, c].filter (· ≠ 0)

private def losing (a b c : ℕ) : Prop :=
  a = 0 ∨
  (0 < b ∧ c = 0 ∧ a % 2 = 0) ∨
  (0 < c ∧ 1 < a ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ (1 < c ∨ b = 1))

private def next (a b c x y z : ℕ) : Prop :=
  (0 < a ∧ (x, y, z) = (b, c, 0)) ∨
  (0 < b ∧ (x, y, z) = (a, c, 0)) ∨
  (0 < c ∧ (x, y, z) = (a, b, 0)) ∨
  (b < a ∧ (x, y, z) = (a - 1, b, c)) ∨
  (c < b ∧ (x, y, z) = (a - 1, b - 1, c)) ∨
  (0 < c ∧ (x, y, z) = (a - 1, b - 1, c - 1))

private theorem next_bounds {a b c x y z : ℕ} (hba : b ≤ a) (hcb : c ≤ b)
    (h : next a b c x y z) : y ≤ x ∧ z ≤ y ∧ x + y + z < a + b + c := by
  simp only [next, Prod.mk.injEq] at h
  omega

private theorem losing_no_next {a b c x y z : ℕ} (hba : b ≤ a) (hcb : c ≤ b)
    (h : losing a b c) (ht : next a b c x y z) : ¬ losing x y z := by
  simp only [next, Prod.mk.injEq] at ht
  simp only [losing] at h ⊢
  omega

private theorem winning_next {a b c : ℕ} (hba : b ≤ a) (hcb : c ≤ b)
    (h : ¬ losing a b c) : ∃ x y z, next a b c x y z ∧ losing x y z := by
  have two_rows (x y : ℕ) (hy : 0 < y) (hx : x % 2 = 0) : losing x y 0 :=
    Or.inr (Or.inl ⟨hy, rfl, hx⟩)
  by_cases hc : c = 0
  · subst c
    by_cases hb : b = 0
    · subst b
      have ha : 0 < a := by simp [losing] at h; omega
      exact ⟨0, 0, 0, Or.inl ⟨ha, rfl⟩, Or.inl rfl⟩
    have ha : a % 2 = 1 := by simp [losing] at h; omega
    by_cases ha1 : a = 1
    · have hb1 : b = 1 := by omega
      refine ⟨0, 0, 0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, ?_⟩)))),
        Or.inl rfl⟩
      simp [ha1, hb1]
    by_cases hab : b < a
    · exact ⟨a - 1, b, 0, Or.inr (Or.inr (Or.inr (Or.inl ⟨hab, rfl⟩))),
        two_rows _ _ (by omega) (by omega)⟩
    · exact ⟨a - 1, b - 1, 0,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩)))),
        two_rows _ _ (by omega) (by omega)⟩
  · by_cases ha : a % 2 = 0
    · exact ⟨a, c, 0, Or.inr (Or.inl ⟨by omega, rfl⟩), two_rows _ _ (by omega) ha⟩
    by_cases hb : b % 2 = 0
    · exact ⟨b, c, 0, Or.inl ⟨by omega, rfl⟩, two_rows _ _ (by omega) hb⟩
    by_cases ha1 : a = 1
    · have hb1 : b = 1 := by omega
      have hc1 : c = 1 := by omega
      refine ⟨0, 0, 0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩)))),
        Or.inl rfl⟩
      simp [ha1, hb1, hc1]
    · have hc1 : c = 1 := by simp [losing] at h; omega
      refine ⟨a - 1, b - 1, 0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩)))),
        two_rows _ _ (by simp [losing] at h; omega) (by omega)⟩
      simp [hc1]

private theorem col_eq {a b c j : ℕ} (hba : b ≤ a) (hcb : c ≤ b)
    (hj : 0 < j) :
    crimColDel (position a b c) j =
      position (if j ≤ a then a - 1 else a) (if j ≤ b then b - 1 else b)
        (if j ≤ c then c - 1 else c) := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0
  all_goals
    by_cases hja : j ≤ a <;> by_cases hjb : j ≤ b <;> by_cases hjc : j ≤ c
  all_goals simp_all [position, crimColDel, Nat.not_le.mpr hj]
  all_goals (repeat rw [List.filter_cons]); simp

private theorem followers {a b c : ℕ} (hba : b ≤ a) (hcb : c ≤ b) (m : List ℕ) :
    m ∈ crimFollowers (position a b c) ↔
      ∃ x y z, next a b c x y z ∧ m = position x y z := by
  have hmax : (position a b c).foldr max 0 = a := by
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0
    all_goals simp_all [position]
  have hrows : m ∈ ((List.range (position a b c).length).map
      (fun i => (position a b c).eraseIdx i)) ↔
      (0 < a ∧ m = position b c 0) ∨ (0 < b ∧ m = position a c 0) ∨
        (0 < c ∧ m = position a b 0) := by
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0
    all_goals simp_all [position, List.range_succ, Nat.pos_iff_ne_zero]
  rw [crimFollowers, List.mem_append, hrows, hmax]
  constructor
  · rintro (h | h)
    · rcases h with ⟨ha, rfl⟩ | ⟨hb, rfl⟩ | ⟨hc, rfl⟩
      · exact ⟨b, c, 0, Or.inl ⟨ha, rfl⟩, rfl⟩
      · exact ⟨a, c, 0, Or.inr (Or.inl ⟨hb, rfl⟩), rfl⟩
      · exact ⟨a, b, 0, Or.inr (Or.inr (Or.inl ⟨hc, rfl⟩)), rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      have hr := List.mem_range'_1.mp hj
      rw [col_eq hba hcb (by omega), ite_eq_left (by omega)]
      by_cases hjb : j ≤ b
      · rw [ite_eq_left hjb]
        by_cases hjc : j ≤ c
        · rw [ite_eq_left hjc]
          exact ⟨a - 1, b - 1, c - 1, by simp [next]; omega, rfl⟩
        · rw [ite_eq_right hjc]
          exact ⟨a - 1, b - 1, c, by simp [next]; omega, rfl⟩
      · rw [ite_eq_right hjb, ite_eq_right (show ¬ j ≤ c by omega)]
        exact ⟨a - 1, b, c, by simp [next]; omega, rfl⟩
  · rintro ⟨x, y, z, hn, hm⟩
    have column (j : ℕ) (hpos : 0 < j) (hbound : j ≤ a)
        (heq : crimColDel (position a b c) j = position x y z) :
        m ∈ List.map (crimColDel (position a b c)) (List.range' 1 a) := by
      have hj : j ∈ List.range' 1 a := List.mem_range'_1.mpr ⟨by omega, by omega⟩
      exact List.mem_map.mpr ⟨j, hj, heq.trans hm.symm⟩
    simp only [next] at hn
    rcases hn with ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩
    all_goals simp only [Prod.mk.injEq] at he
    all_goals obtain ⟨hx, hy, hz⟩ := he
    · exact Or.inl (Or.inl ⟨h, by simpa only [hx, hy, hz] using hm⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨h, by simpa only [hx, hy, hz] using hm⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨h, by simpa only [hx, hy, hz] using hm⟩))
    · refine Or.inr (column a (by omega) le_rfl ?_)
      simp [col_eq hba hcb (by omega : 0 < a), hx, hy, hz,
        show ¬ a ≤ b by omega, show ¬ a ≤ c by omega]
    · refine Or.inr (column b (by omega) hba ?_)
      simp [col_eq hba hcb (by omega : 0 < b), hx, hy, hz, hba, show ¬ b ≤ c by omega]
    · refine Or.inr (column c h (hcb.trans hba) ?_)
      simp [col_eq hba hcb h, hx, hy, hz, hcb, hcb.trans hba]

private theorem losing_aux (fuel a b c : ℕ) (hba : b ≤ a) (hcb : c ≤ b)
    (hf : a + b + c ≤ fuel) : crimLosingAux fuel (position a b c) ↔ losing a b c := by
  induction fuel generalizing a b c with
  | zero =>
    have ha : a = 0 := by omega
    simp [crimLosingAux, losing, ha]
  | succ fuel ih =>
    rw [crimLosingAux]
    constructor
    · intro hfoll
      by_contra hwin
      obtain ⟨x, y, z, hn, hl⟩ := winning_next hba hcb hwin
      obtain ⟨hyx, hzy, hsum⟩ := next_bounds hba hcb hn
      exact hfoll _ ((followers hba hcb _).mpr ⟨x, y, z, hn, rfl⟩)
        ((ih x y z hyx hzy (by omega)).mpr hl)
    · intro hl m hm
      obtain ⟨x, y, z, hn, rfl⟩ := (followers hba hcb m).mp hm
      obtain ⟨hyx, hzy, hsum⟩ := next_bounds hba hcb hn
      exact fun hx => losing_no_next hba hcb hl hn ((ih x y z hyx hzy (by omega)).mp hx)

private theorem position_sum (a b c : ℕ) : (position a b c).sum = a + b + c := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
    simp [position, ha, hb, hc, Nat.add_assoc]

private theorem losing_iff {a b c : ℕ} (hba : b ≤ a) (hcb : c ≤ b) :
    crimLosing (position a b c) ↔ losing a b c := by
  exact losing_aux _ a b c hba hcb (by rw [position_sum])

theorem wishpool_solution : wishpool_target_prop := by
  intro a ha
  have ha0 : a ≠ 0 := by omega
  have h₁ := losing_iff (a := a) (b := a) (c := a) le_rfl le_rfl
  have h₂ := losing_iff (a := a) (b := 1) (c := 1) ha le_rfl
  have h₃ := losing_iff (a := a) (b := 0) (c := 0) (Nat.zero_le _) le_rfl
  simp [position, ha0, losing] at h₁ h₂ h₃
  rw [Nat.odd_iff]
  refine ⟨h₁.trans ?_, h₂, h₃⟩
  omega
