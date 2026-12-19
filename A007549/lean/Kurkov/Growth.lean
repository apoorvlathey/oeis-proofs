import Kurkov.History
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

/-!
# Counting the marked histories by number of blocks

The largest label is always the maximum of one block. Each other block
contributes one mark. Enlarging any existing block preserves the block
count, while a new leaf increases it by one.
-/

namespace Kurkov
open Finset Polynomial Marks

/-- Counts at the actual number of vertices, with zero as a padding term. -/
def A : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | m + 2 => Fintype.card (stage m).H

noncomputable section

/-- Q m counts histories on m+1 vertices by their number of blocks. -/
def Q : ℕ → ℕ[X]
  | 0 => 1
  | m + 1 => ∑ h : (stage m).H, X ^ (((stage m).marks h).card + 1)

@[simp] theorem Q_zero : Q 0 = 1 := rfl

/-- For one old history, count its extensions by their new number of blocks. -/
private theorem branches {m : ℕ} {s : Finset ℕ} (hs : s ⊆ range m) :
    (∑ c : Choice m s, (X : ℕ[X]) ^ ((advance m s c).card + 1)) =
      X * derivative (X ^ (s.card + 1)) + C (m+2) * X * X ^ (s.card + 1) := by
  have absent : m ∉ s := fun h => (Nat.lt_irrefl m) (mem_range.mp (hs h))
  have keep (k : ↥s) : (insert m (s.erase k.val)).card = s.card := by
    have h : m ∉ s.erase k.val := fun hm => absent (erase_subset k.val s hm)
    rw [card_insert_of_not_mem h, card_erase_add_one k.property]
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  simp only [advance, keep, card_insert_of_not_mem absent, sum_const, card_univ,
    Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul]
  rw [derivative_X_pow, Nat.add_sub_cancel, C_eq_natCast]
  have cn : C (m+2) = ((m+2 : ℕ) : ℕ[X]) := C_eq_natCast (m+2)
  rw [cn]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_two, pow_succ]
  ring

theorem Q_step (m : ℕ) :
    Q (m+1) = X * derivative (Q m) + C (m+1) * X * Q m := by
  cases m with
  | zero =>
    rw [Q_zero, Q]
    change (∑ _ : Unit, (X : ℕ[X]) ^ ((∅ : Finset ℕ).card + 1)) = _
    simp
  | succ m =>
    rw [Q, Q]
    change (∑ h : Σ a : (stage m).H, Choice m ((stage m).marks a),
      (X : ℕ[X]) ^ ((advance m ((stage m).marks h.1) h.2).card + 1)) = _
    rw [Fintype.sum_sigma, derivative_sum, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun h _ => branches (bounded m h)

/-- Row m+1, column k+1 of the zero-based A078341 triangle. -/
theorem Q_coeff_step (m k : ℕ) :
    (Q (m + 1)).coeff (k + 1) =
      (m + 1) * (Q m).coeff k + (k + 1) * (Q m).coeff (k + 1) := by
  rw [Q_step, mul_assoc (C (m+1)) X, coeff_add, coeff_X_mul, coeff_derivative,
      coeff_C_mul, coeff_X_mul, Nat.cast_id]
  ring

theorem Q_coeff_zero (m : ℕ) : (Q (m + 1)).coeff 0 = 0 := by
  rw [Q_step, mul_assoc (C (m+1)) X, coeff_add, coeff_C_mul, coeff_X_mul_zero,
      coeff_X_mul_zero, mul_zero, add_zero]

theorem A_eq (m : ℕ) : A (m+1) = (Q m).eval 1 := by
  cases m <;> simp [A, Q, eval_finset_sum]

end
end Kurkov
