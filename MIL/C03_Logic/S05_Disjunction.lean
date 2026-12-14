module
public import MIL.Common
public import Mathlib.Basic.Real.Basic

namespace C03S05

section

variable {x y : ℝ}

example (h : y > x ^ 2) : y > 0 ∨ y < -1 := by
  left
  linarith [pow_two_nonneg x]

example (h : -y > x ^ 2 + 1) : y > 0 ∨ y < -1 := by
  right
  linarith [pow_two_nonneg x]

example (h : y > 0) : y > 0 ∨ y < -1 := by
  exact Or.inl h
  -- left
  -- apply h

example (h : y < -1) : y > 0 ∨ y < -1 :=
  Or.inr h

example : x < |y| → x < y ∨ x < -y := by
  rcases le_or_gt 0 y with h | h
  · rw [abs_of_nonneg h]
    intro h
    left
    exact h
  · rw [abs_of_neg h]
    intro h
    right
    exact h

example : x < |y| → x < y ∨ x < -y := by
  cases le_or_gt 0 y
  case inl h =>
    rw [abs_of_nonneg h]
    intro h; left; exact h
  case inr h =>
    rw [abs_of_neg h]
    intro h; right; exact h

example : x < |y| → x < y ∨ x < -y := by
  cases le_or_gt 0 y
  next h =>
    rw [abs_of_nonneg h]
    intro h; left; exact h
  next h =>
    rw [abs_of_neg h]
    intro h; right; exact h

example : x < |y| → x < y ∨ x < -y := by
  match le_or_gt 0 y with
    | Or.inl h =>
      rw [abs_of_nonneg h]
      intro h; left; exact h
    | Or.inr h =>
      rw [abs_of_neg h]
      intro h; right; exact h

namespace MyAbs

theorem le_abs_self (x : ℝ) : x ≤ |x| := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h]
    linarith

theorem neg_le_abs (x : ℝ) : -x ≤ |x| := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h]
    linarith
  · rw [abs_of_neg h]

#check sub_eq_add_neg

theorem abs_add_le (x y : ℝ) : |x + y| ≤ |x| + |y| := by
  rcases le_or_gt 0 (x+y) with h | h
  · rw [abs_of_nonneg h]
    linarith [le_abs_self x, le_abs_self y]
  · rw [abs_of_neg h]
    rw [neg_add, ← sub_eq_add_neg]
    linarith [neg_le_abs x, neg_le_abs y]

theorem lt_abs : x < |y| ↔ x < y ∨ x < -y := by
  rcases le_or_gt 0 y with h | h

  · rw [abs_of_nonneg h]
    constructor

    intro h1
    exact Or.inl h1

    intro h1
    rcases h1 with h | h
    exact h
    linarith

  · rw [abs_of_neg h]
    constructor

    exact Or.inr

    intro h1
    rcases h1 with h | h
    linarith
    exact h

theorem abs_lt : |x| < y ↔ -y < x ∧ x < y := by
  constructor

  · show |x| < y → -y < x ∧ x < y

    intro h
    rcases le_or_gt 0 x with h1 | h1

    rw [abs_of_nonneg h1] at h
    constructor
    linarith [h, h1]
    exact h

    rw [abs_of_neg h1] at h
    constructor
    linarith [h, h1]
    linarith [h, h1]

  · show -y < x ∧ x < y → |x| < y

    intro h
    rcases h with ⟨h1, h2⟩
    rcases le_or_gt 0 x with h3 | h3

    rw [abs_of_nonneg h3]
    exact h2

    rw [abs_of_neg h3]
    linarith [h1, h2, h3]

end MyAbs

end

example {x : ℝ} (h : x ≠ 0) : x < 0 ∨ x > 0 := by
  rcases lt_trichotomy x 0 with xlt | xeq | xgt
  · left
    exact xlt
  · contradiction
  · right; exact xgt

example {m n k : ℕ} (h : m ∣ n ∨ m ∣ k) : m ∣ n * k := by
  rcases h with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rw [mul_assoc]
    apply dvd_mul_right
  · rw [mul_comm, mul_assoc]
    apply dvd_mul_right

example {z : ℝ} (h : ∃ x y, z = x ^ 2 + y ^ 2 ∨ z = x ^ 2 + y ^ 2 + 1) : z ≥ 0 := by
  rcases h with ⟨xh, yh, zh⟩
  rcases zh with zhl | zhr
  <;> linarith [pow_two_nonneg xh, pow_two_nonneg yh]

#check eq_zero_or_eq_zero_of_mul_eq_zero

example {x : ℝ} (h : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  have h1 : (x+1)*(x-1) = 0 := by
    ring
    linarith

  rcases eq_zero_or_eq_zero_of_mul_eq_zero h1 with h2 | h2
  right
  linarith
  left
  linarith

example {x y : ℝ} (h : x ^ 2 = y ^ 2) : x = y ∨ x = -y := by
  have h1 : (x+y)*(x-y) = 0 := by
    ring
    linarith

  rcases eq_zero_or_eq_zero_of_mul_eq_zero h1 with h2 | h2
  right
  linarith
  left
  linarith
section
variable {R : Type*} [CommRing R] [IsDomain R]
variable (x y : R)

example (h : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  have h1 : (x+1)*(x-1) = 0 := by
    ring
    calc
      -1 + x ^ 2 = -1 + 1 := by
        rw [h]
      _  = 0 := by ring

  rcases eq_zero_or_eq_zero_of_mul_eq_zero h1 with h2 | h2
  right
  rw [← add_zero (-1), ← h2, add_comm x, ← add_assoc]
  ring

  left
  rw [← add_zero 1, ← h2, sub_eq_add_neg, add_comm x, ← add_assoc, ← sub_eq_add_neg]
  ring

example (h : x ^ 2 = y ^ 2) : x = y ∨ x = -y := by
    have h1 : (x+y)*(x-y) = 0 := by
      ring
      rw [h]
      ring

    rcases eq_zero_or_eq_zero_of_mul_eq_zero h1 with h2 | h2
    right
    rw [← add_zero (-y), ← h2, add_comm x, ← add_assoc]
    ring

    left
    rw [← add_zero y, ← h2, sub_eq_add_neg, add_comm x, ← add_assoc]
    ring

end

example (P : Prop) : ¬¬P → P := by
  intro h
  cases em P
  · assumption
  · contradiction

example (P : Prop) : ¬¬P → P := by
  intro h
  by_cases h' : P
  · assumption
  contradiction

example (P Q : Prop) : P → Q ↔ ¬P ∨ Q := by
  constructor

  · show (P → Q) → ¬P ∨ Q
    intro h
    by_cases h' : P
    right
    apply h h'
    left
    exact h'

  · show ¬P ∨ Q → P → Q
    intro h1 h2
    by_cases h' : P
    contrapose h1
    intro h3
    rcases h3 with h4 | h4
    contradiction
    contradiction
    contradiction
