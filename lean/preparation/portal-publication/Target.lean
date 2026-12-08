import Mathlib.Algebra.LinearRecurrence
import Mathlib.Algebra.Field.Rat

/-- At offset 1, the increasing ranges of `a` and `b` partition the positive integers. -/
structure KimberlingMosesConjecture8.OffsetOneSolution (a b : ℕ → ℕ) : Prop where
  a_mono : StrictMono a
  b_mono : StrictMono b
  a_pos : ∀ n, 0 < a n
  b_pos : ∀ n, 0 < b n
  disjoint : ∀ i j, a i ≠ b j
  covers : ∀ x, 0 < x → x ∈ Set.range a ∪ Set.range b
  b_zero : b 0 = 1
  equation : ∀ n, a n = b (2 * n) + b (4 * n) + 1

/-- `r` lists exactly the indices where `a` takes the upper value in Theorem 7. -/
def KimberlingMosesConjecture8.IsIndexEnumeration (a r : ℕ → ℕ) : Prop :=
  StrictMono r ∧ Set.range r = {n | a n = 7 * n + 4}

/-- Kimberling–Moses Conjecture 8, §4, p. 9, first assertion. -/
def wishpool_target_prop : Prop :=
  ∀ a b r : ℕ → ℕ,
    KimberlingMosesConjecture8.OffsetOneSolution a b →
    KimberlingMosesConjecture8.IsIndexEnumeration a r →
    ¬ ∃ recurrence : LinearRecurrence ℚ,
      0 < recurrence.order ∧ recurrence.IsSolution (fun n => (r n : ℚ))
