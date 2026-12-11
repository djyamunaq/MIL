module
public import MIL.Common
public import Mathlib.Basic.Real.Basic

namespace C03S03

section
variable (a b : ℝ)

example (h : a < b) : ¬b < a := by
  intro h'
  have : a < a := lt_trans h h'
  apply lt_irrefl a this

def FnUb (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ x, f x ≤ a

def FnLb (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ x, a ≤ f x

def FnHasUb (f : ℝ → ℝ) :=
  ∃ a, FnUb f a

def FnHasLb (f : ℝ → ℝ) :=
  ∃ a, FnLb f a

variable (f : ℝ → ℝ)

example (h : ∀ a, ∃ x, f x > a) : ¬FnHasUb f := by
  intro fnub
  rcases fnub with ⟨a, fnuba⟩
  rcases h a with ⟨x, hx⟩

  have h1 : f x ≤ a := by
    apply fnuba x

  have h2 : f x < f x := by
    calc
      f x ≤ a := by apply h1
      _ < f x := by apply hx

  apply lt_irrefl (f x) h2

  -- linarith

example (h : ∀ a, ∃ x, f x < a) : ¬FnHasLb f := by
  intro fnlb
  rcases fnlb with ⟨a, fnlba⟩
  rcases h a with ⟨x, hx⟩

  have h1 : a ≤ f x := by
    apply fnlba x

  have h2 : f x < a := by
    apply hx

  have h3 : f x < f x := by
    linarith [h1, h2]

  apply lt_irrefl (f x) h3

example : ¬FnHasUb fun x ↦ x := by
  intro fnub
  rcases fnub with ⟨a, fnuba⟩

  have h1 : a+1 ≤ a := by
    apply fnuba (a+1)

  linarith

#check (not_le_of_gt : a > b → ¬a ≤ b)
#check (not_lt_of_ge : a ≥ b → ¬a < b)
#check (lt_of_not_ge : ¬a ≥ b → a < b)
#check (le_of_not_gt : ¬a > b → a ≤ b)

example (h : Monotone f) (h' : f a < f b) : a < b := by
  have h1 : ¬a ≥ b := by
    intro ageb
    have : f a ≥ f b := by
      apply h ageb
    linarith [this, h']

  apply lt_of_not_ge h1

example (h : a ≤ b) (h' : f b < f a) : ¬Monotone f := by
  intro mf

  have h1 : f b ≥ f a := by
    apply mf h

  linarith [h', h1]

example : ¬∀ {f : ℝ → ℝ}, Monotone f → ∀ {a b}, f a ≤ f b → a ≤ b := by
  intro h
  let f := fun x : ℝ ↦ (0 : ℝ)
  have monof : Monotone f := by
    have (x₁ : ℝ) (x₂ : ℝ) (h1 : x₁ ≤ x₂) : f x₁ ≤ f x₂ := by
      calc
        f x₁ = 0 := by
          unfold f; rfl
        _ ≤ 0 := by
          norm_num
        0 ≤ f x₂ := by
          unfold f; rfl

    exact this

  have h1 : f 1 ≤ f 0 := le_refl _

  have h2 : (1 : ℝ) <= (0 : ℝ) := by
    apply h monof h1

  linarith

#check le_of_not_gt
example (x : ℝ) (h : ∀ ε > 0, x < ε) : x ≤ 0 := by
  have h1 : ¬0 < x := by
    intro zltx
    apply lt_irrefl x
    apply h x
    apply zltx

  apply le_of_not_gt h1

end

section
variable {α : Type*} (P : α → Prop) (Q : Prop)

example (h : ¬∃ x, P x) : ∀ x, ¬P x := by
  intro a pa
  apply h
  use a

example (h : ∀ x, ¬P x) : ¬∃ x, P x := by
  intro expx
  rcases expx with ⟨a, pa⟩
  apply h a pa

example (h : ¬∀ x, P x) : ∃ x, ¬P x := by
  push Not at h
  exact h

example (h : ∃ x, ¬P x) : ¬∀ x, P x := by
  intro axpx
  rcases h with ⟨a, pa⟩

  have npa : P a := by
    apply axpx a

  exact pa npa
  -- contradiction

example (h : ¬∀ x, P x) : ∃ x, ¬P x := by
  by_contra h'
  apply h
  intro x
  show P x
  by_contra h''
  exact h' ⟨x, h''⟩

example (h : ¬¬Q) : Q := by
  by_contra h1
  apply h
  apply h1

example (h : Q) : ¬¬Q := by
  intro h1
  apply h1 h

end

section
variable (f : ℝ → ℝ)

example (h : ¬FnHasUb f) : ∀ a, ∃ x, f x > a := by
  intro a
  by_contra h1
  apply h
  use a
  intro b
  apply le_of_not_gt
  intro altfb
  apply h1
  use (discharger := skip) b
  apply altfb

example (h : ¬∀ a, ∃ x, f x > a) : FnHasUb f := by
  push Not at h
  exact h

example (h : ¬FnHasUb f) : ∀ a, ∃ x, f x > a := by
  dsimp only [FnHasUb, FnUb] at h
  push Not at h
  exact h

example (h : ¬Monotone f) : ∃ x y, x ≤ y ∧ f y < f x := by
  dsimp only [Monotone] at h
  push Not at h
  exact h

example (h : ¬FnHasUb f) : ∀ a, ∃ x, f x > a := by
  contrapose! h
  exact h

example (x : ℝ) (h : ∀ ε > 0, x ≤ ε) : x ≤ 0 := by
  contrapose! h
  use x / 2
  constructor <;> linarith

end

section
variable (a : ℕ)

example (h : 0 < 0) : a > 37 := by
  exfalso
  apply lt_irrefl 0
  apply h

example (h : 0 < 0) : a > 37 :=
  absurd h (lt_irrefl 0)

example (h : 0 < 0) : a > 37 := by
  have h' : ¬0 < 0 := lt_irrefl 0
  contradiction

end
