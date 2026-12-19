import Weighted.Fixed
import Mathlib.Tactic.LinearCombination

/-!
# Ordered rooted trees by number of generators (A108524)

A leaf and a unary node each contribute one generator. At a root with
at least two children, all generators lie in the ordered list of subtrees.
We characterize the resulting counting series by the finite arity recurrence.
This is a proof about coefficients, without a type of concrete trees.
-/

namespace Weighted
open Series Finset

/-- The zero constant coefficient aligns the first term of A108524 with degree one. -/
def trees : Series := X * root 0 (2 - X)

theorem trees_zero : trees.c 0 = 0 := by simp [trees]

theorem trees_eq : trees = X + (2 - X) * trees ^ 2 := by
  unfold trees
  linear_combination X * root_eq 0 (2 - X)

theorem trees_unique {y : Series} (h0 : y.c 0 = 0)
    (h : y = X + (2 - X) * y ^ 2) : y = trees := by
  apply cancel (u := 1 - (2 - X) * (y + trees)) (by simp [h0, trees_zero])
  linear_combination h - trees_eq

/-- The reversion equation recorded by Peter Bala in A108524. -/
theorem trees_reversion : trees * (1 - 2 * trees) = X * (1 - trees ^ 2) := by
  linear_combination trees_eq

/-- Bower's radical formula with the denominator cleared. -/
theorem trees_radical : (1 + (2 * X - 4) * trees) ^ 2 = 1 - 8 * X + 4 * X ^ 2 := by
  linear_combination (4 * X - 8) * trees_eq

theorem trees_branch : (1 + (2 * X - 4) * trees).c 0 = 1 := by
  simp [trees_zero]

/-- Split forests into zero, one, or at least two trees. In the last case
attaching a root gives a tree whose root contributes no generator. -/
def forests : Series := 1 + trees + (trees - (X + X * trees))

theorem forests_eq : forests = 1 + trees * forests := by
  unfold forests
  linear_combination trees_eq

theorem trees_forest : trees = X + X * trees + trees ^ 2 * forests := by
  unfold forests
  linear_combination (1 + trees) * trees_eq

/-- A tuple of `k` trees contains at least `k` generators, even before
counting any further trees in the series `a`. -/
theorem trees_pow_vanish (a : Series) {k n : ℕ} (h : n < k) :
    (trees ^ k * a).c n = 0 := by
  have van (m : ℕ) : Agree (trees ^ m * a) 0 m := by
    induction m with
    | zero => exact fun _ hi => by omega
    | succ m ih =>
      rw [pow_succ', mul_assoc]
      simpa only [mul_zero] using ih.lift_mul trees_zero
  exact van k n h

/-- A root of arity at least two has either exactly `i+2` children for
some `i < m`, or an initial segment of `m+2` children and an arbitrary tail. -/
private theorem expand_forests (m n : ℕ) :
    (trees ^ 2 * forests).c n =
      (∑ i ∈ range m, (trees ^ (i + 2)).c n) + (trees ^ (m + 2) * forests).c n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have step : trees ^ (m + 2) * forests =
        trees ^ (m + 2) + trees ^ (m + 1 + 2) * forests := by
      rw [show m + 1 + 2 = m + 2 + 1 by omega, pow_succ, mul_assoc]
      linear_combination trees ^ (m + 2) * forests_eq
    rw [ih, step, add_c, sum_range_succ, ← add_assoc]

/-- The three terms count roots with zero, one, or `i+2` children.
Only arities at most `n` can occur in degree `n`. -/
theorem trees_arity (n : ℕ) (hn : 1 ≤ n) :
    trees.c n = (X + X * trees).c n + ∑ i ∈ range (n - 1), (trees ^ (i + 2)).c n := by
  have eq := congrArg (fun s : Series => s.c n) trees_forest
  change trees.c n = (X + X * trees + trees ^ 2 * forests).c n at eq
  rw [add_c, expand_forests (n - 1),
    trees_pow_vanish forests (show n < n - 1 + 2 by omega), add_zero] at eq
  exact eq

/-- Each factor in a product of at least two nonempty tree series can
use only lower coefficients in a fixed degree. -/
private theorem arity_agree {y : Series} {n : ℕ} (h0 : y.c 0 = 0)
    (h : Agree y trees n) (i : ℕ) :
    Agree (y ^ (i + 2)) (trees ^ (i + 2)) (n + 1) := by
  have hp (k : ℕ) : Agree (y ^ k) (trees ^ k) n := by
    induction k with
    | zero => simp only [pow_zero]; exact same _ _
    | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul h
  have hz : (trees ^ (i + 1)).c 0 = 0 := by
    rw [pow_succ, mul_zero_c, trees_zero, mul_zero]
  intro k hk
  rw [pow_succ' y (i + 1), pow_succ' trees (i + 1),
    (hp (i + 1)).lift_mul h0 k hk, mul_comm y, mul_comm trees, h.lift_mul hz k hk]

/-- The finite child-arity recurrence itself determines the series. -/
theorem trees_arity_unique {y : Series} (h0 : y.c 0 = 0)
    (h : ∀ n : ℕ, 1 ≤ n →
      y.c n = (X + X * y).c n + ∑ i ∈ range (n - 1), (y ^ (i + 2)).c n) :
    y = trees := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · rw [hn, h0, trees_zero]
    have hprev : Agree y trees n := ih
    have hn' : 1 ≤ n := by omega
    rw [h n hn', trees_arity n hn', add_c, add_c, hprev.lift n (Nat.lt_succ_self n)]
    exact congrArg (_ + ·) (sum_congr rfl fun i _ =>
      arity_agree h0 hprev i n (Nat.lt_succ_self n))

end Weighted
