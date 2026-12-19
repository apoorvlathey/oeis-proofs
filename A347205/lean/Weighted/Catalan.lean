import Weighted.Series
import Mathlib.Algebra.BigOperators.Fin

/-!
# Generalized Catalan convolutions

The generating functions in A064062 and A064063 have the form
`G(x) = 1 / (1 - x C(p x))`, with the ordinary Catalan series `C`.
Their self-convolutions define A115197 and A116867, respectively.
This construction uses only finite coefficient recursions.
-/

namespace Weighted
open Series Finset

/-- Ordinary Catalan numbers, defined by the first-return recurrence. -/
def cat : ℕ → ℤ
  | 0 => 1
  | n + 1 => ∑ i : Fin (n + 1), cat i * cat (n - i)

@[simp] theorem cat_zero : cat 0 = 1 := by rw [cat]

theorem cat_succ (n : ℕ) :
    cat (n + 1) = ∑ i ∈ range (n + 1), cat i * cat (n - i) := by
  rw [cat, sum_range]

/-- The ordinary Catalan series evaluated at `p x`. -/
def catAt (p : ℤ) : Series := ⟨fun n => p ^ n * cat n⟩

@[simp] theorem catAt_c (p : ℤ) (n : ℕ) : (catAt p).c n = p ^ n * cat n := rfl

theorem catAt_eq (p : ℤ) : catAt p = 1 + (p : Series) * X * (catAt p) ^ 2 := by
  rw [mul_assoc]
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [add_c, one_succ, zero_add, cast_mul_c, X_mul_succ, sq, mul_c,
      catAt_c, cat_succ, mul_sum, mul_sum]
    apply sum_congr rfl
    intro i hi
    have he : p ^ i * p ^ (n - i) = p ^ n := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
    rw [catAt_c, catAt_c, pow_succ, ← he]
    ring

/-- Coefficients of `1 / (1 - x C(p x))`. The cases `p = 2, 3` give
A064062 and A064063, both with initial index zero. -/
def gen (p : ℤ) : ℕ → ℤ
  | 0 => 1
  | n + 1 => ∑ i : Fin (n + 1), p ^ (i : ℕ) * cat i * gen p (n - i)

@[simp] theorem gen_zero (p : ℤ) : gen p 0 = 1 := by rw [gen]

theorem gen_succ (p : ℤ) (n : ℕ) :
    gen p (n + 1) = ∑ i ∈ range (n + 1), p ^ i * cat i * gen p (n - i) := by
  rw [gen, sum_range]

def genSeries (p : ℤ) : Series := ⟨gen p⟩

@[simp] theorem genSeries_c (p : ℤ) (n : ℕ) : (genSeries p).c n = gen p n := rfl

theorem gen_eq (p : ℤ) : (1 - X * catAt p) * genSeries p = 1 := by
  rw [sub_mul, one_mul, mul_assoc]
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [sub_c, X_mul_succ, mul_c, genSeries_c, gen_succ, one_succ]
    exact sub_self _

/-- The self-convolutions defining A115197 (`p = 2`) and A116867 (`p = 3`). -/
def conv (p : ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ range (n + 1), gen p i * gen p (n - i)

theorem conv_eq (p : ℤ) (n : ℕ) : ((genSeries p) ^ 2).c n = conv p n := by
  rw [sq, mul_c]
  rfl

end Weighted
