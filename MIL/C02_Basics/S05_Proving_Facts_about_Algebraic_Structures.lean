module
public import MIL.Common
public import Mathlib.Topology.MetricSpace.Basic

section
variable {α : Type*} [PartialOrder α]
variable (x y z : α)

#check x ≤ y
#check (le_refl x : x ≤ x)
#check (le_trans : x ≤ y → y ≤ z → x ≤ z)
#check (le_antisymm : x ≤ y → y ≤ x → x = y)


#check x < y
#check (lt_irrefl x : ¬ (x < x))
#check (lt_trans : x < y → y < z → x < z)
#check (lt_of_le_of_lt : x ≤ y → y < z → x < z)
#check (lt_of_lt_of_le : x < y → y ≤ z → x < z)

example : x < y ↔ x ≤ y ∧ x ≠ y :=
  lt_iff_le_and_ne

end

section
variable {α : Type*} [Lattice α]
variable (x y z : α)

#check x ⊓ y
#check (inf_le_left : x ⊓ y ≤ x)
#check (inf_le_right : x ⊓ y ≤ y)
#check (le_inf : z ≤ x → z ≤ y → z ≤ x ⊓ y)
#check x ⊔ y
#check (le_sup_left : x ≤ x ⊔ y)
#check (le_sup_right : y ≤ x ⊔ y)
#check (sup_le : x ≤ z → y ≤ z → x ⊔ y ≤ z)

example : x ⊓ y = y ⊓ x := by
  apply le_antisymm

  show x ⊓ y ≤ y ⊓ x
  · apply le_inf
    · apply inf_le_right
    · apply inf_le_left

  show y ⊓ x ≤ x ⊓ y
  · apply le_inf
    · apply inf_le_right
    · apply inf_le_left

example : x ⊓ y ⊓ z = x ⊓ (y ⊓ z) := by
  apply le_antisymm

  · show x ⊓ y ⊓ z ≤ x ⊓ (y ⊓ z)
    · apply le_inf
      · calc
        x ⊓ y ⊓ z ≤ x ⊓ y := by
          · apply inf_le_left
        _ ≤ x := by
          apply inf_le_left

      · apply le_inf
        · calc
          x ⊓ y ⊓ z ≤ x ⊓ y := by
            · apply inf_le_left
          _ ≤ y := by
            · apply inf_le_right
        · apply inf_le_right

  · show x ⊓ (y ⊓ z) ≤ x ⊓ y ⊓ z
    · apply le_inf
      · apply le_inf
        · apply inf_le_left
        · calc
          x ⊓ (y ⊓ z) ≤ y ⊓ z := by
            · apply inf_le_right
          _ ≤ y := by
            · apply inf_le_left
      · calc
        x ⊓ (y ⊓ z) ≤ y ⊓ z := by
          · apply inf_le_right
        _ ≤ z := by
          · apply inf_le_right

example : x ⊔ y = y ⊔ x := by
  apply le_antisymm

  show x ⊔ y ≤ y ⊔ x
  · apply sup_le
    · apply le_sup_right
    · apply le_sup_left

  show y ⊔ x ≤ x ⊔ y
  · apply sup_le
    · apply le_sup_right
    · apply le_sup_left

example : x ⊔ y ⊔ z = x ⊔ (y ⊔ z) := by
  apply le_antisymm

  · show x ⊔ y ⊔ z ≤ x ⊔ (y ⊔ z)
    · apply sup_le
      · apply sup_le
        · apply le_sup_left
        · calc
          y ≤ y ⊔ z := by
            · apply le_sup_left
          _ ≤ x ⊔ (y ⊔ z) := by
            · apply le_sup_right

      · calc
        z ≤ y ⊔ z := by
          · apply le_sup_right
        _ ≤ x ⊔ (y ⊔ z) := by
          · apply le_sup_right

  · show x ⊔ (y ⊔ z) ≤ x ⊔ y ⊔ z
    · apply sup_le
      · calc
        x ≤ x ⊔ y := by
          · apply le_sup_left
        _ ≤ x ⊔ y ⊔ z := by
          · apply le_sup_left

      · apply sup_le
        · calc
          y ≤ x ⊔ y := by
            · apply le_sup_right
          _ ≤ x ⊔ y ⊔ z := by
            · apply le_sup_left
        · apply le_sup_right

theorem absorb1 : x ⊓ (x ⊔ y) = x := by
  apply le_antisymm

  · show x ⊓ (x ⊔ y) ≤ x
    · apply inf_le_left

  · show x ≤ x ⊓ (x ⊔ y)
    · apply le_inf
      · apply le_refl
      · apply le_sup_left

theorem absorb2 : x ⊔ x ⊓ y = x := by
  apply le_antisymm

  · show x ⊔ x ⊓ y ≤ x
    · apply sup_le
      · apply le_refl
      · apply inf_le_left

  · show x ≤ x ⊔ x ⊓ y
    · apply le_sup_left

end

section
variable {α : Type*} [DistribLattice α]
variable (x y z : α)

#check (inf_sup_left x y z : x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z)
#check (inf_sup_right x y z : (x ⊔ y) ⊓ z = x ⊓ z ⊔ y ⊓ z)
#check (sup_inf_left x y z : x ⊔ y ⊓ z = (x ⊔ y) ⊓ (x ⊔ z))
#check (sup_inf_right x y z : x ⊓ y ⊔ z = (x ⊔ z) ⊓ (y ⊔ z))
end

section
variable {α : Type*} [Lattice α]
variable (a b c : α)

example (h : ∀ x y z : α, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z) : a ⊔ b ⊓ c = (a ⊔ b) ⊓ (a ⊔ c) := by
  apply le_antisymm

  · show a ⊔ b ⊓ c ≤ (a ⊔ b) ⊓ (a ⊔ c)
    · apply sup_le
      · apply le_inf
        · apply le_sup_left
        · apply le_sup_left
      · apply le_inf
        · calc
          b ⊓ c ≤ b := by
            · apply inf_le_left
          _ ≤ a ⊔ b := by
            · apply le_sup_right
        · calc
          b ⊓ c ≤ c := by
            · apply inf_le_right
          _ ≤ a ⊔ c := by
            · apply le_sup_right

  · show (a ⊔ b) ⊓ (a ⊔ c) ≤ a ⊔ b ⊓ c
    have h1 : ∀ a b c : α, c ⊓ a ⊔ b ⊓ c ≤ a ⊔ b ⊓ c := by
      intro a b c
      apply sup_le
      calc
        c ⊓ a ≤ a := by
          apply inf_le_right
        _ ≤ a ⊔ b ⊓ c := by
          apply le_sup_left
      apply le_sup_right

    · rw [h]
      · apply sup_le
        · calc
          (a ⊔ b) ⊓ a ≤ a := by
            apply inf_le_right
          _ ≤ a ⊔ b ⊓ c := by
            apply le_sup_left

        · calc
        (a ⊔ b) ⊓ c = c ⊓ (a ⊔ b) := by
          apply inf_comm
        _ = c ⊓ a ⊔ c ⊓ b := by
          apply h
        _ = c ⊓ a ⊔ b ⊓ c := by
          rw [inf_comm b]
        _ ≤ a ⊔ b ⊓ c := by
          apply h1

example (h : ∀ x y z : α, x ⊔ y ⊓ z = (x ⊔ y) ⊓ (x ⊔ z)) : a ⊓ (b ⊔ c) = a ⊓ b ⊔ a ⊓ c := by
  sorry

end

section
variable {R : Type*} [Ring R] [PartialOrder R] [IsStrictOrderedRing R]
variable (a b c : R)

#check add_le_add_left
#check (add_le_add_right : a ≤ b → ∀ c, c + a ≤ c + b)
#check (mul_pos : 0 < a → 0 < b → 0 < a * b)
#check (mul_nonneg : 0 ≤ a → 0 ≤ b → 0 ≤ a * b)

-- theorem aux1 (h : a ≤ b) : 0 ≤ b - a := by
--   have h1 : b - a + a ≤ b - a + b := by
--     apply add_le_add_right
--     apply h

--   have h2 : b ≤ b - a + b := by
--     conv_lhs => rw [← add_zero b]
--     conv_lhs => rw [← neg_add_cancel a, ← add_assoc, ← sub_eq_add_neg]
--     apply h1

--   have h3 : 0 + b ≤ b - a + b := by
--     conv_lhs => rw [zero_add b]
--     apply h2

--   have h4: 0 ≤ b - a := by
--     apply le_of_add_le_add_right h3

--   exact h4

theorem aux1 (h : a ≤ b) : 0 ≤ b - a := by
  calc
    0 = -a + a := (neg_add_cancel a).symm
    _ ≤ -a + b := add_le_add_right h (-a)
    _ = b - a  := neg_add_eq_sub a b

theorem aux2 (h: 0 ≤ b - a) : a ≤ b := by
  calc
    a = a + 0 := by
      rw [add_zero]
    _ ≤ a + (b - a) := by
      apply add_le_add_right h a
    _ = b := by
      rw [add_comm, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]

example (h : a ≤ b) (h' : 0 ≤ c) : a * c ≤ b * c := by
  have h1: 0 ≤ (b - a)*c := by
    apply mul_nonneg (aux1 _ _ h) h'

  rw [sub_mul] at h1
  exact aux2 _ _ h1

end

section
variable {X : Type*} [MetricSpace X]
variable (x y z : X)

#check (dist_self x : dist x x = 0)
#check (dist_comm x y : dist x y = dist y x)
#check (dist_triangle x y z : dist x z ≤ dist x y + dist y z)

example (x y : X) : 0 ≤ dist x y := by
  have h1 : 2 * 0 ≤ 2 * dist x y := by
    rw [mul_zero]
    rw [← dist_self x]
    rw [two_mul]
    conv_rhs => arg 2; rw [dist_comm]
    apply dist_triangle

  apply le_of_mul_le_mul_left h1 (by norm_num)

end

#check mul_le_mul_of_nonneg_left