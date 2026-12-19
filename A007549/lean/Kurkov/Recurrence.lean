import Kurkov.Flip

/-!
# From the two halves of the row to the polynomial recurrence

The general identity permits a level multiplier a and a constant
coefficient c on changes of a single bit. Kurkov's recurrence uses
a = m + 2 and c = 1.
-/
namespace Kurkov
open Finset Polynomial
noncomputable section

/-- A level-dependent multiplier and constant edge weight. -/
theorem row_step (w : ℕ → ℕ) (m a c : ℕ)
    (hw : ∀ j < 2 ^ m, w (2 ^ m + j) = a * w j + c * liftSum w m j) :
    row w (m+1) = (1 + C a * X) * row w m + C c * X * derivative (row w m) := by
  rw [← flip, add_mul, one_mul, add_assoc]
  unfold row
  rw [pow_succ 2 m, Nat.mul_two, sum_range_add]
  congr 1
  · apply sum_congr rfl
    intro j hj
    rw [wt_pad (mem_range.mp hj)]
  · rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [hw j (mem_range.mp hj), wt_high (mem_range.mp hj), pow_succ, map_add, map_mul, map_mul]
    ring

theorem P_step (m : ℕ) :
    P (m+1) = (1 + C (m+2) * X) * P m + X * derivative (P m) := by
  simpa only [P, map_one, one_mul] using
    row_step b m (m+2) 1 (fun _ hj => by rw [high hj, one_mul])

end
end Kurkov
