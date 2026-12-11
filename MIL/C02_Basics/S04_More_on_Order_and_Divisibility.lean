module
public import MIL.Common
public import Mathlib.Basic.Real.Basic

namespace C02S04

section
variable (a b c d : ℝ)

#check (min_le_left a b : min a b ≤ a)
#check (min_le_right a b : min a b ≤ b)
#check (le_min : c ≤ a → c ≤ b → c ≤ min a b)

example : min a b = min b a := by
  apply le_antisymm
  · show min a b ≤ min b a
    apply le_min
    · apply min_le_right
    apply min_le_left
  · show min b a ≤ min a b
    apply le_min
    · apply min_le_right
    apply min_le_left

example : min a b = min b a := by
  have h : ∀ x y : ℝ, min x y ≤ min y x := by
    intro x y
    apply le_min
    apply min_le_right
    apply min_le_left
  apply le_antisymm
  apply h
  apply h

example : min a b = min b a := by
  apply le_antisymm
  repeat
    apply le_min
    apply min_le_right
    apply min_le_left

example : max a b = max b a := by
  have h : ∀ x y : ℝ, max x y ≤ max y x := by
    intro x y
    apply max_le
    apply le_max_right
    apply le_max_left
  apply le_antisymm
  apply h
  apply h

example : min (min a b) c = min a (min b c) := by

  have h1: ∀ x y z : ℝ, min (min x y) z ≤ x := by
    intro x y z
    calc
      min (min x y) z ≤ min x y := by apply min_le_left
      _ ≤ x := by apply min_le_left

  have h2: ∀ x y z : ℝ, min (min x y) z ≤ y := by
    intro x y z
    calc
      min (min x y) z ≤ min x y := by apply min_le_left
      _ ≤ y := by apply min_le_right

  have h3: ∀ x y z : ℝ, min x (min y z) ≤ y := by
    intro x y z
    calc
      min x (min y z) ≤ min y z := by apply min_le_right
      _ ≤ y := by apply min_le_left

  have h4: ∀ x y z : ℝ, min x (min y z) ≤ z := by
    intro x y z
    calc
      min x (min y z) ≤ min y z := by apply min_le_right
      _ ≤ z := by apply min_le_right

  have h5 : ∀ x y z : ℝ, min (min x y) z ≤ min x (min y z) := by
    intro x y z
    apply le_min
    apply h1
    apply le_min
    apply h2
    apply min_le_right

  have h6 : ∀ x y z : ℝ, min x (min y z) ≤ min (min x y) z := by
    intro x y z
    apply le_min
    apply le_min
    apply min_le_left
    apply h3
    apply h4

  apply le_antisymm
  apply h5
  apply h6

#check add_neg_cancel_right

theorem aux : min a b + c ≤ min (a + c) (b + c) := by
  apply le_min

  · show min a b + c ≤ a + c
    apply add_le_add_left
    apply min_le_left

  · show min a b + c ≤ b + c
    apply add_le_add_left
    apply min_le_right

example : min a b + c = min (a + c) (b + c) := by
  apply le_antisymm

  · show min a b + c ≤ min (a + c) (b + c)
    apply aux

  -- · show min (a + c) (b + c) ≤ min a b + c
  --   have h : min (a + c) (b + c) = min (a + c) (b + c) + c + -c := by simp
  --   rw [h, add_assoc, add_comm c, ← add_assoc]
  --   apply add_le_add_left
  --   calc
  --     min (a + c) (b + c) + -c ≤ min (a + c + -c) (b + c + -c) := by apply aux
  --     _ = min (a + 0) (b + 0) := by simp
  --     _ = min a b := by simp

  · show min (a + c) (b + c) ≤ min a b + c
    calc
      min (a + c) (b + c) = min (a + c) (b + c) + -c + c := by simp
      _ ≤ min (a + c + -c) (b + c + -c) + c := by
        apply add_le_add_left
        apply aux
      _ = min a b + c := by simp


#check (abs_add_le : ∀ a b : ℝ, |a + b| ≤ |a| + |b|)
#check (add_sub_cancel_right : ∀ a b : ℝ, a + b - b = a)

example : |a| - |b| ≤ |a - b| :=
  calc
    |a| - |b| = |a + b - b| - |b| := by
      rw [add_sub_cancel_right]
      -- apply add_sub_cancel_right -- Why can't apply?

    _ = |a - b + b| - |b| := by simp

    _ ≤ |a - b| + |b| - |b| := by
      apply sub_le_sub_right
      apply abs_add_le
    
    _ = |a - b| := by simp

end

section
variable (w x y z : ℕ)

example (h₀ : x ∣ y) (h₁ : y ∣ z) : x ∣ z :=
  dvd_trans h₀ h₁

example : x ∣ y * x * z := by
  apply dvd_mul_of_dvd_left
  apply dvd_mul_left

example : x ∣ x ^ 2 := by
  apply dvd_mul_left

example (h : x ∣ w) : x ∣ y * (x * z) + x ^ 2 + w ^ 2 := by
  · apply dvd_add
    · apply dvd_add
      · apply dvd_mul_of_dvd_right
        · apply dvd_mul_of_dvd_left  
          · apply dvd_refl
      · apply dvd_mul_left
    · apply dvd_pow
      · apply h
      · norm_num

end

section
variable (m n : ℕ)

#check (Nat.gcd_zero_right n : Nat.gcd n 0 = n)
#check (Nat.gcd_zero_left n : Nat.gcd 0 n = n)
#check (Nat.lcm_zero_right n : Nat.lcm n 0 = 0)
#check (Nat.lcm_zero_left n : Nat.lcm 0 n = 0)

#check (Nat.gcd_greatest)
#check (Nat.gcd_dvd)
#check (Nat.dvd_gcd)

example : Nat.gcd m n = Nat.gcd n m := by
  apply Nat.dvd_antisymm

  · show m.gcd n ∣ n.gcd m
    · apply Nat.dvd_gcd
      · apply Nat.gcd_dvd_right
      · apply Nat.gcd_dvd_left
  
  · show n.gcd m ∣ m.gcd n 
    · apply Nat.dvd_gcd
      · apply Nat.gcd_dvd_right
      · apply Nat.gcd_dvd_left

end
