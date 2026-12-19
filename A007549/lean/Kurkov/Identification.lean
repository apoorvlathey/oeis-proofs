import Kurkov.Growth
import Kurkov.Recurrence
import Kurkov.GraphTheorem

namespace Kurkov
open Finset Polynomial
noncomputable section

/-- Matching the binary and insertion recurrences. -/
theorem refinement (m : ℕ) : Q (m+1) = X * P m := by
  induction m with
  | zero => simp [Q_step]
  | succ m ih =>
    rw [Q_step, ih, P_step, derivative_mul, derivative_X]
    ring

namespace Graph

theorem count_eq (m : ℕ) : a (m+2) = A (m+2) := by
  rw [a, ← Nat.card_congr (graphEquiv m), Nat.card_eq_fintype_card, A]

/-- The finite sum over the concrete adjacency structures themselves. -/
def blockPolynomial (m : ℕ) : ℕ[X] :=
  letI := Fintype.ofEquiv _ (graphEquiv m)
  ∑ g : {g : Net // Increasing g (m+2)}, X ^ blockNumber g.val (m+2)

theorem polynomial_eq (m : ℕ) : blockPolynomial m = Q (m+1) := by
  letI := Fintype.ofEquiv _ (graphEquiv m)
  unfold blockPolynomial
  rw [← Equiv.sum_comp (graphEquiv m), Q]
  exact sum_congr rfl fun h _ =>
    congrArg (fun k : ℕ => (X : ℕ[X]) ^ k) (number_of_blocks m h)

theorem polynomial (m : ℕ) : blockPolynomial m = X * P m :=
  (polynomial_eq m).trans (refinement m)

end Graph
end
end Kurkov
