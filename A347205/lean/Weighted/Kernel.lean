import Weighted.Binary
import Weighted.Fixed
import Mathlib.Tactic.LinearCombination

/-!
# Eliminate the auxiliary shifts by a coefficientwise recurrence

H j is the generating series of f(n,j) in n. T has zero constant
coefficient, and T D = X. Thus the error at shift j in the elimination
depends only on lower degree coefficients of the error at shift j+1.
-/
namespace Weighted
open Series Finset
variable (p q : ℤ)

def H (j : ℕ) : Series := ⟨fun n => f p q n j⟩
def S := H p q 0

theorem S_c (n : ℕ) : (S p q).c n = ∑ k ∈ range (2^n), b p q k := f_sum p q n

theorem H_zero : (1-X)*S p q = 1 + X*H p q 1 := by
  rw [sub_mul, one_mul, S]
  ext n
  cases n with
  | zero => simp [H,f_init]
  | succ n =>
    rw [sub_c, X_mul_succ, add_c, one_succ, zero_add, X_mul_succ]
    exact sub_eq_of_eq_add (f_zero p q n)

theorem H_step (j : ℕ) :
    (1-((q : Series)-p)*X)*H p q (j+1) =
      1-(p : Series) + X*H p q (j+2) + p*H p q j := by
  rw [← Int.cast_sub, sub_mul, one_mul, mul_assoc]
  ext n
  cases n with
  | zero =>
    simp only [sub_c, add_c, cast_mul_c, mul_zero_c, X_zero, one_zero, zero_mul,
      mul_zero, sub_zero, add_zero, H, f_init]
    rw [C_cast]
    simp [const]
  | succ n =>
    rw [sub_c,cast_mul_c,X_mul_succ,add_c,add_c,sub_c,one_succ,
      X_mul_succ,cast_mul_c]
    rw [C_cast]
    simp only [H, const, Nat.succ_ne_zero, if_false, sub_zero, zero_add]
    exact sub_eq_of_eq_add (f_step p q n j)

def T : Series := X * root ((q : Series)-p) p
def D : Series := 1 - (p : Series)*T p q - ((q : Series)-p)*X

@[simp] theorem T_zero : (T p q).c 0 = 0 := by simp [T]

theorem kernel : T p q * D p q = X := by
  unfold D T
  linear_combination X * (root_eq ((q : Series)-p) (p : Series))

def A (j : ℕ) : Series := D p q * H p q (j+1) - (p : Series) * H p q j

theorem A_step (j : ℕ) : A p q j = 1-p + T p q * A p q (j+1) := by
  unfold A
  have e : D p q = 1-((q : Series)-p)*X - (p : Series)*T p q := by unfold D; ring
  rw [mul_sub (T p q), ← mul_assoc (T p q) (D p q), kernel, e]
  linear_combination H_step p q j

theorem A_elim (j : ℕ) : (1-T p q)*A p q j = 1-(p : Series) := by
  let E := fun i => (1-T p q)*A p q i - (1-(p : Series))
  have h (i : ℕ) : E i = T p q * E (i+1) := by
    dsimp only [E]
    rw [A_step p q i]
    ring
  exact sub_eq_zero.mp (vanishing (T_zero p q) E h j)

/-- A common generating-function identity valid for all integer weights. -/
theorem joint : (1-T p q)*(1-X-(p : Series)*T p q)*S p q = 1-(p : Series)*T p q := by
  have start : T p q * A p q 0 = (1-X-(p : Series)*T p q)*S p q - 1 := by
    rw [A, mul_sub, ← mul_assoc, kernel]
    change X * H p q 1 - T p q * ((p : Series)*S p q) = _
    linear_combination -H_zero p q
  linear_combination (T p q) * A_elim p q 0 - (1-T p q) * start

theorem joint_explicit (r : Series) (h : r = 1+X*(((q : Series)-p)*r + p*r^2)) :
    (1-X*r)*(1-X-(p : Series)*X*r)*S p q = 1-(p : Series)*X*r := by
  rw [root_unique _ _ h, mul_assoc (p : Series) X]
  exact joint p q

end Weighted
