module
public import MIL.Common
public import Mathlib.Basic.Real.Basic

namespace C03S06

def ConvergesTo (s : ℕ → ℝ) (a : ℝ) :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, |s n - a| < ε

example : (fun x y : ℝ ↦ (x + y) ^ 2) = fun x y : ℝ ↦ x ^ 2 + 2 * x * y + y ^ 2 := by
  ext u v
  ring

example (a b : ℝ) : |a| = |a - b + b| := by
  congr
  ring

#check mul_lt_mul_iff_left
example {a : ℝ} (h : 1 < a) : a < a * a := by
  convert! (mul_lt_mul_iff_left₀ _).2 h
  · rw [one_mul]
  exact lt_trans zero_lt_one h

theorem convergesTo_const (a : ℝ) : ConvergesTo (fun _x : ℕ ↦ a) a := by
  intro ε εpos
  use 0
  intro n nge
  rw [sub_self, abs_zero]
  apply εpos

#check max_le_iff
theorem convergesTo_add {s t : ℕ → ℝ} {a b : ℝ}
      (cs : ConvergesTo s a) (ct : ConvergesTo t b) :
    ConvergesTo (fun n ↦ s n + t n) (a + b) := by
  intro ε εpos
  dsimp -- this line is not needed but cleans up the goal a bit.
  have ε2pos : 0 < ε / 2 := by linarith
  rcases cs (ε / 2) ε2pos with ⟨Ns, hs⟩
  rcases ct (ε / 2) ε2pos with ⟨Nt, ht⟩
  use max Ns Nt
  intro n ha

  obtain ⟨has, hat⟩ := max_le_iff.mp ha
  -- have hasle : |s n - a| < ε / 2 := by
  --   apply hs n has
  -- have hatle : |t n - b| < ε / 2 := by
  --   apply ht n hat

  have h1 : |s n + t n - (a + b)| ≤ |s n - a| + |t n - b| := by
    calc
      |s n + t n - (a + b)| = |(s n - a) + (t n - b)| := by
        ring
      _ ≤ |s n - a| + |t n - b| := by
        apply abs_add_le

  have h2 : |s n + t n - (a + b)| < ε := by
    calc
      |s n + t n - (a + b)| ≤ |s n - a| + |t n - b| := by
        apply h1
      _ < (ε / 2) + |t n - b| := by
        linarith [hs n has]
      _ < (ε / 2) + (ε / 2) := by
        linarith [ht n hat]
      _ ≤ ε := by
        linarith

  exact h2

theorem convergesTo_mul_const {s : ℕ → ℝ} {a : ℝ} (c : ℝ) (cs : ConvergesTo s a) :
    ConvergesTo (fun n ↦ c * s n) (c * a) := by
  by_cases h : c = 0
  · convert convergesTo_const 0
    · rw [h]
      ring
    rw [h]
    ring

  have acpos : 0 < |c| := abs_pos.mpr h
  intro ε εpos
  have h1 : 0 < ε / |c| := by apply div_pos εpos acpos
  rcases cs (ε / |c|) h1 with ⟨Ns, hs⟩
  use Ns
  intro n nge
  dsimp

  have h2 : c * s n - c * a = c * (s n - a) := by ring
  have h3 : |c*(s n - a)| = |c| * |(s n - a)| := by apply abs_mul
  have h4 : |c * s n - c * a| = |c| * |s n - a| := by
    rw [h2]
    apply h3

  rw [h4]

  rw [← lt_div_iff₀' acpos]

  exact hs n nge

#check abs_add_le
#check abs_sub_abs_le_abs_sub
#check sub_lt_iff_lt_add'
theorem exists_abs_le_of_convergesTo {s : ℕ → ℝ} {a : ℝ} (cs : ConvergesTo s a) :
    ∃ N b, ∀ n, N ≤ n → |s n| < b := by
  rcases cs 1 zero_lt_one with ⟨N, h⟩
  use N, |a| + 1

  intro n nge

  rw [← sub_lt_iff_lt_add']

  linarith [abs_sub_abs_le_abs_sub (s n) a, (h n nge)]

#check mul_lt_mul_iff_left₀
#check mul_lt_mul_iff_left
theorem aux {s t : ℕ → ℝ} {a : ℝ} (cs : ConvergesTo s a) (ct : ConvergesTo t 0) :
    ConvergesTo (fun n ↦ s n * t n) 0 := by
  intro ε εpos
  dsimp
  rcases exists_abs_le_of_convergesTo cs with ⟨N₀, B, h₀⟩
  have Bpos : 0 < B := lt_of_le_of_lt (abs_nonneg _) (h₀ N₀ (le_refl _))
  have pos₀ : ε / B > 0 := div_pos εpos Bpos
  rcases ct _ pos₀ with ⟨N₁, h₁⟩
  use max N₀ N₁
  intro n ngemax

  -- have ngeN₀ : n ≥ N₀ := (max_le_iff.mp ngemax).left
  -- have ngeN₁ : n ≥ N₁ := (max_le_iff.mp ngemax).right

  obtain ⟨ngeN₀, ngeN₁⟩ := max_le_iff.mp ngemax

  rw [sub_zero, abs_mul]

  by_cases h : t n = 0

  rw [h, abs_zero, mul_zero]
  exact εpos

  by_cases h' : s n = 0

  rw [h', abs_zero, zero_mul]
  exact εpos

  have abstnpos : |t n| > 0 := by
    apply abs_pos.mpr h

  have abssnpos : |s n| > 0 := by
    apply abs_pos.mpr h'

  calc
    |s n| * |t n| < B * |t n| := by
      apply (mul_lt_mul_iff_left₀ abstnpos).mpr (h₀ n ngeN₀)
    _ = B * |t n - 0| := by ring
    _ < B * (ε / B) := by
      apply (mul_lt_mul_iff_right₀ abssnpos).mpr (h₁ n ngeN₁)
    sorry


theorem convergesTo_mul {s t : ℕ → ℝ} {a b : ℝ}
      (cs : ConvergesTo s a) (ct : ConvergesTo t b) :
    ConvergesTo (fun n ↦ s n * t n) (a * b) := by
  have h₁ : ConvergesTo (fun n ↦ s n * (t n + -b)) 0 := by
    apply aux cs
    convert convergesTo_add ct (convergesTo_const (-b))
    ring
  have := convergesTo_add h₁ (convergesTo_mul_const b cs)
  convert convergesTo_add h₁ (convergesTo_mul_const b cs) using 1
  · ext; ring
  ring

theorem convergesTo_unique {s : ℕ → ℝ} {a b : ℝ}
      (sa : ConvergesTo s a) (sb : ConvergesTo s b) :
    a = b := by
  by_contra abne
  have : |a - b| > 0 := by sorry
  let ε := |a - b| / 2
  have εpos : ε > 0 := by
    change |a - b| / 2 > 0
    linarith
  rcases sa ε εpos with ⟨Na, hNa⟩
  rcases sb ε εpos with ⟨Nb, hNb⟩
  let N := max Na Nb
  have absa : |s N - a| < ε := by sorry
  have absb : |s N - b| < ε := by sorry
  have : |a - b| < |a - b| := by sorry
  exact lt_irrefl _ this

section
variable {α : Type*} [LinearOrder α]

def ConvergesTo' (s : α → ℝ) (a : ℝ) :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, |s n - a| < ε

end
