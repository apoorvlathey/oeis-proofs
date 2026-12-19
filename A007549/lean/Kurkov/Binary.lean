import Kurkov.Bits

/-!
# The recurrence of Mikhail Kurkov, OEIS A007549, 21 July 2024

The functional rhs keeps the two occurrences of the zero-bit factor
in the original expression. The theorem high splits the word at its
leading bit, which is the form used to count insertion histories.
-/
namespace Kurkov
open Finset

/-- Every recursive call is strictly smaller, even in the literal OEIS expression. -/
theorem call_lt {n k : ℕ} (hk : k < L n) :
    f n + 2 ^ k * (1 - R n k) < n := by
  have hn : n ≠ 0 := by
    rintro rfl
    simp [L] at hk
  have p : 2 ^ L n ≤ n := Nat.pow_log_le_self _ hn
  have q : 2 ^ k < 2 ^ L n := Nat.pow_lt_pow_right (by decide) hk
  have r : 2 ^ k * (1 - R n k) ≤ 2 ^ k := by
    simpa using Nat.mul_le_mul_left (2 ^ k) (show 1 - R n k ≤ 1 by omega)
  unfold f
  omega

/-- A total step functional in the exact arithmetic notation of Kurkov. -/
def rhs (w : ℕ → ℕ) (n : ℕ) : ℕ :=
  (L n + 2) * w (f n) +
    ∑ k ∈ range (L n), (1 - R n k) * w (f n + 2 ^ k * (1 - R n k))

theorem depends {n : ℕ} (hn : n ≠ 0) {u v : ℕ → ℕ}
    (h : ∀ i < n, u i = v i) : rhs u n = rhs v n := by
  have hf : f n < n := Nat.sub_lt (Nat.pos_of_ne_zero hn) (by exact Nat.two_pow_pos _)
  unfold rhs
  rw [h _ hf]
  congr 1
  exact sum_congr rfl fun k hk => congrArg _ (h _ (call_lt (mem_range.mp hk)))

def b (n : ℕ) : ℕ :=
  if n = 0 then 1 else rhs (fun i => if _h : i < n then b i else 0) n
termination_by n

@[simp] theorem b_zero : b 0 = 1 := by rw [b]; simp

theorem original {n : ℕ} (hn : n ≠ 0) : b n = rhs b n := by
  rw [b, if_neg hn]
  apply depends hn
  intro i hi
  simp [hi]

theorem unique (w : ℕ → ℕ) (h0 : w 0 = 1) (hs : ∀ n, n ≠ 0 → w n = rhs w n) :
    w = b := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, h0]
    rw [hs n hn, original hn]
    exact depends hn ih

def liftSum (w : ℕ → ℕ) (m j : ℕ) :=
  ∑ k ∈ range m, if j.testBit k then 0 else w (j + 2 ^ k)

theorem high {m j : ℕ} (hj : j < 2 ^ m) :
    b (2 ^ m + j) = (m+2) * b j + liftSum b m j := by
  have hn : 2 ^ m + j ≠ 0 := by have := Nat.two_pow_pos m; omega
  rw [original hn]
  simp only [rhs, f, leading hj, Nat.add_sub_cancel_left, liftSum]
  congr 1
  apply sum_congr rfl
  intro k hk
  rw [digit, Nat.testBit_two_pow_add_gt (mem_range.mp hk)]
  cases j.testBit k <;> simp

end Kurkov
