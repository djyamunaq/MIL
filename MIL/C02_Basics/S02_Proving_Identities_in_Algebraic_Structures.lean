module
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Basic.Real.Basic
public import MIL.Common

section
variable (R : Type*) [Ring R]

#check (add_assoc : ∀ a b c : R, a + b + c = a + (b + c))
#check (add_comm : ∀ a b : R, a + b = b + a)
#check (zero_add : ∀ a : R, 0 + a = a)
#check (neg_add_cancel : ∀ a : R, -a + a = 0)
#check (mul_assoc : ∀ a b c : R, a * b * c = a * (b * c))
#check (mul_one : ∀ a : R, a * 1 = a)
#check (one_mul : ∀ a : R, 1 * a = a)
#check (mul_add : ∀ a b c : R, a * (b + c) = a * b + a * c)
#check (add_mul : ∀ a b c : R, (a + b) * c = a * c + b * c)

end

section
variable (R : Type*) [CommRing R]
variable (a b c d : R)

example : c * b * a = b * (a * c) := by ring

example : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by ring

example : (a + b) * (a - b) = a ^ 2 - b ^ 2 := by ring

example (hyp : c = d * a + b) (hyp' : b = a * d) : c = 2 * a * d := by
  rw [hyp, hyp']
  ring

end

namespace MyRing
variable {R : Type*} [Ring R]

theorem add_zero (a : R) : a + 0 = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : R) : a + -a = 0 := by rw [add_comm, neg_add_cancel]

#check MyRing.add_zero
#check add_zero

end MyRing

namespace MyRing
variable {R : Type*} [Ring R]

theorem neg_add_cancel_left (a b : R) : -a + (a + b) = b := by
  rw [← add_assoc, neg_add_cancel, zero_add]

-- Prove these:
theorem add_neg_cancel_right (a b : R) : a + b + -b = a := by
  rw [add_assoc, add_comm b, neg_add_cancel, add_zero]

theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  rw [← zero_add b, ← zero_add c]
  rw [← neg_add_cancel a]
  rw [add_assoc, h, ← add_assoc]


theorem add_right_cancel {a b c : R} (h : a + b = c + b) : a = c := by
  rw [← add_zero a, ← add_zero c, ← add_neg_cancel b, ← add_assoc, h, ← add_assoc]

theorem mul_zero (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← mul_add, add_zero, add_zero]
  rw [add_left_cancel h]

theorem zero_mul (a : R) : 0 * a = 0 := by
  have h : 0*a + 0*a = 0*a + 0 := by
    rw [← add_mul, add_zero, add_zero]
  rw [add_left_cancel h]

theorem neg_eq_of_add_eq_zero {a b : R} (h : a + b = 0) : -a = b := by
  rw [← zero_add b, ← neg_add_cancel a, add_assoc, h, add_zero]

theorem eq_neg_of_add_eq_zero {a b : R} (h : a + b = 0) : a = -b := by
  rw [← add_zero a, ← neg_add_cancel b, add_comm, add_assoc, add_comm b, h, add_zero]

theorem neg_zero : (-0 : R) = 0 := by
  apply neg_eq_of_add_eq_zero
  rw [add_zero]

theorem neg_neg (a : R) : - -a = a := by
  apply neg_eq_of_add_eq_zero
  rw [neg_add_cancel]

end MyRing

-- Examples.
section
variable {R : Type*} [Ring R]

example (a b : R) : a - b = a + -b :=
  sub_eq_add_neg a b

end

example (a b : ℝ) : a - b = a + -b :=
  rfl

example (a b : ℝ) : a - b = a + -b := by
  rfl

namespace MyRing
variable {R : Type*} [Ring R]

theorem self_sub (a : R) : a - a = 0 := by
  rw [← neg_add_cancel a, add_comm, ← sub_eq_add_neg]

theorem one_add_one_eq_two : 1 + 1 = (2 : R) := by
  norm_num

theorem two_mul (a : R) : 2 * a = a + a := by
  rw [← one_add_one_eq_two]
  rw [add_mul]
  rw [one_mul]

end MyRing

section
variable (A : Type*) [AddGroup A]

#check (add_assoc : ∀ a b c : A, a + b + c = a + (b + c))
#check (zero_add : ∀ a : A, 0 + a = a)
#check (neg_add_cancel : ∀ a : A, -a + a = 0)

end

section
variable {G : Type*} [Group G]

#check (mul_assoc : ∀ a b c : G, a * b * c = a * (b * c))
#check (one_mul : ∀ a : G, 1 * a = a)
#check (inv_mul_cancel : ∀ a : G, a⁻¹ * a = 1)

namespace MyGroup

theorem self_mul_eq_self {a : G} (h : a * a = a) : a = 1 := by
  rw [← h, ← inv_mul_cancel a, ← one_mul (a*a), ← mul_assoc, ← inv_mul_cancel a, mul_assoc, h, mul_assoc, h]

theorem eq_mul_self {a b : G} (h : a * b = a) : b = 1 := by
  rw [← one_mul b, ← inv_mul_cancel a, mul_assoc, h]

theorem inv_mul_eq_self {a b : G} (h : b * a = a) : b⁻¹ * a = a := by
  rw [← one_mul a, ← inv_mul_cancel b, mul_assoc, h]
  conv_rhs => rw [← one_mul a, ← inv_mul_cancel b, mul_assoc, h, ← mul_assoc]
  rw [← mul_assoc]

theorem mul_inv_cancel (a : G) : a * a⁻¹ = 1 := by
  apply self_mul_eq_self
  rw [mul_assoc]
  conv_lhs => arg 2; rw [← mul_assoc, inv_mul_cancel]
  rw [one_mul]

theorem mul_one (a : G) : a * 1 = a := by
  rw [← inv_mul_cancel a, ← mul_assoc, mul_inv_cancel, one_mul]

theorem inv_unique {a b : G} (h: a⁻¹ = b⁻¹) : a = b := by
  rw [← mul_one a, ← inv_mul_cancel b, ← mul_assoc, ← h, mul_inv_cancel, one_mul]

theorem inv_eq_of_mul {x y : G} (h : x * y = 1) : x⁻¹ = y := by
  rw [← one_mul y, ← inv_mul_cancel x, mul_assoc, h, mul_one]

theorem mul_inv_rev (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  apply inv_eq_of_mul
  rw [mul_assoc]
  conv_lhs => arg 2; rw [← mul_assoc, mul_inv_cancel, one_mul]
  rw [mul_inv_cancel]

theorem mul_eq_self {a b : G} (h : b * a = a) : b = 1 := by
  rw [← mul_one b, ← mul_inv_cancel a, ← mul_assoc, h]


end MyGroup

end
