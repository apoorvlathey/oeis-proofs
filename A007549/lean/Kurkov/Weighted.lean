import Kurkov.Binary
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

/-!
# Polynomials indexed by Hamming weight

The coefficient of degree r is the total weight of words having r
set bits. Taking w = b gives the polynomial P of Section 3.
-/
namespace Kurkov
open Finset Polynomial
noncomputable section

def row (w : ℕ → ℕ) (m : ℕ) : ℕ[X] :=
  ∑ j ∈ range (2 ^ m), C (w j) * X ^ wt m j

def P := row b

@[simp] theorem P_zero : P 0 = 1 := by simp [P, row, wt, bits]

theorem P_one (m : ℕ) : (P m).eval 1 = ∑ j ∈ range (2 ^ m), b j := by
  simp [P, row, eval_finset_sum]

end
end Kurkov
