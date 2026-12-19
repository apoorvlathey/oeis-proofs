import Weighted.Special
import Weighted.Symmetry
import Weighted.Trees

/-!
# The four sums in OEIS A347205

The target sequences are specified independently by their published
coefficient recurrences or generating functions. The object decompositions
giving these recurrences are described in the manuscript.
-/
namespace Weighted
open Series Finset

def A006318 (n : ℕ) := schroeder.c n
def A115197 (n : ℕ) := conv 2 n
def A108524 (n : ℕ) := trees.c n
def A116867 (n : ℕ) := conv 3 n

theorem sum_21 (n : ℕ) :
    ∑ k ∈ range (2^n), b 2 1 k = A006318 n := by
  rw [← S_c, schroeder_series]; rfl

theorem sum_22 (n : ℕ) :
    ∑ k ∈ range (2^n), b 2 2 k = A115197 n := by
  rw [← S_c, diagonal, conv_eq]; rfl

theorem tree_series : X*S 3 1 = trees :=
  trees_unique (by simp) tree_equation

theorem sum_31 (n : ℕ) :
    ∑ k ∈ range (2^n), b 3 1 k = A108524 (n+1) := by
  rw [A108524, ← tree_series, X_mul_succ, S_c]

theorem sum_33 (n : ℕ) :
    ∑ k ∈ range (2^n), b 3 3 k = A116867 n := by
  rw [← S_c, diagonal, conv_eq]; rfl

theorem initial :
    A006318 0 = 1 ∧ A115197 0 = 1 ∧ A108524 1 = 1 ∧ A116867 0 = 1 := by
  have h (p q : ℤ) : ∑ k ∈ range (2^0), b p q k = 1 := by
    rw [← f_sum, f_init]
  exact ⟨(sum_21 0).symm.trans (h _ _), (sum_22 0).symm.trans (h _ _),
    (sum_31 0).symm.trans (h _ _), (sum_33 0).symm.trans (h _ _)⟩

/-- Quantification over the original recurrence, including its positive-even guard. -/
theorem four (w : ℕ → ℤ → ℤ → ℤ) (h0 : ∀ p q, w 0 p q = 1)
    (ho : ∀ r p q, w (2*r+1) p q = w r p q)
    (he : ∀ r p q, 0 < r →
      w (2*r) p q = p*w r p q + q*w (r-2^v2 r) p q) (n : ℕ) :
    (∑ k ∈ range (2^n), w k 2 1) = A006318 n ∧
    (∑ k ∈ range (2^n), w k 2 2) = A115197 n ∧
    (∑ k ∈ range (2^n), w k 3 1) = A108524 (n+1) ∧
    (∑ k ∈ range (2^n), w k 3 3) = A116867 n := by
  have h (p q : ℤ) : IsBinary p q (fun k => w k p q) :=
    ⟨h0 p q, fun r => ho r p q, fun r => he r p q⟩
  have eq (k : ℕ) (p q : ℤ) : w k p q = b p q k := congrFun (h p q).eq_b k
  simp only [eq]
  exact ⟨sum_21 n, sum_22 n, sum_31 n, sum_33 n⟩

/-- This version accepts any natural-valued implementation and nonnegative weights. -/
theorem four_nat (w : ℕ → ℕ → ℕ → ℕ) (h0 : ∀ p q, w 0 p q = 1)
    (ho : ∀ r p q, w (2*r+1) p q = w r p q)
    (he : ∀ r p q, 0 < r →
      w (2*r) p q = p*w r p q + q*w (r-2^v2 r) p q) (n : ℕ) :
    ((∑ k ∈ range (2^n), w k 2 1 : ℕ) : ℤ) = A006318 n ∧
    ((∑ k ∈ range (2^n), w k 2 2 : ℕ) : ℤ) = A115197 n ∧
    ((∑ k ∈ range (2^n), w k 3 1 : ℕ) : ℤ) = A108524 (n+1) ∧
    ((∑ k ∈ range (2^n), w k 3 3 : ℕ) : ℤ) = A116867 n := by
  have cast (p q : ℕ) : IsBinary p q (fun k => (w k p q : ℤ)) := by
    constructor
    · simp [h0]
    · intro r; simp [ho]
    · intro r hr
      simp only [he r p q hr, Nat.cast_add, Nat.cast_mul, lowbit]
  have aux (p q : ℕ) :
      ((∑ k ∈ range (2^n), w k p q : ℕ) : ℤ) = ∑ k ∈ range (2^n), b p q k := by
    rw [Nat.cast_sum]
    exact sum_congr rfl fun k _ => congrFun (cast p q).eq_b k
  simp only [aux, Nat.cast_ofNat, Nat.cast_one]
  exact ⟨sum_21 n, sum_22 n, sum_31 n, sum_33 n⟩

end Weighted
