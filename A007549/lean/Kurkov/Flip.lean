import Kurkov.Weighted

/-!
# Keep the position of the flipped bit

Reindexing separately at each position counts a word once for each
of its set bits. This multiplicity is the coefficient in the formal
derivative and accounts for the contribution from block enlargements.
-/
namespace Kurkov
open Finset Polynomial
noncomputable section

/-- In each fixed coordinate the zero-to-one map is a bijection. -/
theorem flip_at (w : ℕ → ℕ) {m k : ℕ} (hk : k < m) :
    (∑ j ∈ (range (2 ^ m)).filter (fun j : ℕ => j.testBit k = false),
      C (w (j + 2 ^ k)) * X ^ wt m j) =
    ∑ r ∈ (range (2 ^ m)).filter (fun r : ℕ => r.testBit k = true),
      C (w r) * X ^ (wt m r - 1) := by
  refine sum_bij (fun j _ => j + 2 ^ k) ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨a, c⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_range.mpr (set_lt (mem_range.mp a) hk c), by simp [setBit c]⟩
  · intro i _ j _ hij
    exact Nat.add_right_cancel hij
  · intro r hr
    obtain ⟨a, c⟩ := mem_filter.mp hr
    obtain ⟨h,e⟩ := clear c
    exact ⟨r - 2 ^ k, mem_filter.mpr ⟨mem_range.mpr
      ((Nat.sub_le _ _).trans_lt (mem_range.mp a)), h⟩, e⟩
  · intro j hj
    rw [wt_set hk (mem_filter.mp hj).2, Nat.add_sub_cancel]

/-- The identity is uniform in the weight function, including zero weights. -/
theorem flip (w : ℕ → ℕ) (m : ℕ) :
    row (liftSum w m) m = derivative (row w m) := by
  unfold row
  have entry (j : ℕ) :
      C (liftSum w m j) * X ^ wt m j =
        ∑ k ∈ range m, if j.testBit k = false then
          C (w (j + 2 ^ k)) * X ^ wt m j else 0 := by
    rw [liftSum, map_sum, sum_mul]
    apply sum_congr rfl
    intro k _
    cases j.testBit k <;> simp
  simp_rw [entry]
  rw [sum_comm, derivative_sum]
  trans ∑ k ∈ range m, ∑ r ∈ range (2 ^ m), if r.testBit k = true then
    C (w r) * X ^ (wt m r - 1) else 0
  · apply sum_congr rfl
    intro k hk
    rw [← sum_filter, ← sum_filter]
    exact flip_at w (mem_range.mp hk)
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [← sum_filter, sum_const, nsmul_eq_mul, derivative_C_mul_X_pow]
  change (wt m r : ℕ[X]) * _ = _
  rw [map_mul, C_eq_natCast]
  ring

end
end Kurkov
