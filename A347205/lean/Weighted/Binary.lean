import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# From A347205 to a recurrence for sums

The even rule uses the largest power of two dividing a positive integer.
After splitting the summation index by parity, that power is known explicitly
on the odd part of each scaled row. No division by a weight is needed.
-/

namespace Weighted

/-- Exponent in A007814 on positive inputs. The search bound follows from
`2 ^ e ∣ n → 2 ^ e ≤ n` when `n > 0`. The value at zero is unused. -/
def v2 (n : ℕ) : ℕ :=
  Nat.findGreatest (fun e => 2 ^ e ∣ n) (Nat.log 2 n)

/-- The weight of the least significant set bit of a positive integer. -/
def lowbit (n : ℕ) : ℕ := 2 ^ v2 n

theorem v2_spec {n : ℕ} (hn : 0 < n) :
    2 ^ v2 n ∣ n ∧ ∀ e : ℕ, 2 ^ e ∣ n → e ≤ v2 n := by
  constructor
  · exact Nat.findGreatest_spec (P := fun e => 2 ^ e ∣ n)
      (Nat.zero_le (Nat.log 2 n)) (by simp)
  · intro e he
    exact Nat.le_findGreatest (P := fun e => 2 ^ e ∣ n)
      (Nat.le_log_of_pow_le (by decide : 1 < 2) (Nat.le_of_dvd hn he)) he

/-- Natural subtraction in the even rule agrees with ordinary subtraction. -/
theorem lowbit_le {n : ℕ} (hn : 0 < n) : lowbit n ≤ n :=
  Nat.le_of_dvd hn (v2_spec hn).1

theorem lowbit_pow_mul_odd (j k : ℕ) :
    lowbit (2 ^ j * (2 * k + 1)) = 2 ^ j := by
  have hj : 0 < (2 : ℕ) ^ j := pow_pos (by decide) j
  have hn := Nat.mul_pos hj (Nat.succ_pos (2 * k))
  obtain ⟨hd, hm⟩ := v2_spec hn
  unfold lowbit
  congr 1
  apply Nat.le_antisymm
  · by_contra h
    have hd' := (pow_dvd_pow (2 : ℕ) (Nat.lt_of_not_ge h)).trans hd
    rw [pow_succ, Nat.mul_dvd_mul_iff_left hj] at hd'
    omega
  · exact hm j (dvd_mul_right _ _)

/-- The literal weighted rules from A347205, with integer values and weights. -/
structure IsBinary (p q : ℤ) (w : ℕ → ℤ) : Prop where
  zero : w 0 = 1
  odd (n : ℕ) : w (2 * n + 1) = w n
  even (n : ℕ) (hn : 0 < n) :
    w (2 * n) = p * w n + q * w (n - lowbit n)

/-- A347205 with arguments ordered as the two weights followed by the index. -/
def b (p q : ℤ) (k : ℕ) : ℤ :=
  if k = 0 then 1
  else if k % 2 = 1 then b p q (k / 2)
  else p * b p q (k / 2) + q * b p q (k / 2 - lowbit (k / 2))
termination_by k
decreasing_by all_goals omega

theorem b_isBinary (p q : ℤ) : IsBinary p q (b p q) := by
  constructor
  · rw [b, if_pos rfl]
  · intro n
    rw [b, if_neg (by omega), if_pos (by omega),
      show (2 * n + 1) / 2 = n by omega]
  · intro n hn
    rw [b, if_neg (by omega), if_neg (by omega),
      show 2 * n / 2 = n by omega]

theorem IsBinary.eq_b {p q : ℤ} {w : ℕ → ℤ} (hw : IsBinary p q w) : w = b p q := by
  have hb := b_isBinary p q
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · rw [hz, hw.zero, hb.zero]
    by_cases ho : n % 2 = 1
    · have he : n = 2 * (n / 2) + 1 := by omega
      rw [he, hw.odd, hb.odd, ih (n / 2) (by omega)]
    · have he : n = 2 * (n / 2) := by omega
      have hp : 0 < n / 2 := by omega
      rw [he, hw.even _ hp, hb.even _ hp, ih (n / 2) (by omega),
        ih (n / 2 - lowbit (n / 2)) (by omega)]

theorem existsUnique_binary (p q : ℤ) : ∃! w, IsBinary p q w :=
  ⟨b p q, b_isBinary p q, fun _ hw => hw.eq_b⟩

/-- The sum over a binary row after appending `j` zero bits to each index. -/
def f (p q : ℤ) (n j : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (2 ^ n), b p q (2 ^ j * k)

theorem f_sum (p q : ℤ) (n : ℕ) :
    f p q n 0 = ∑ k ∈ Finset.range (2 ^ n), b p q k := by
  simp [f]

theorem f_init (p q : ℤ) (j : ℕ) : f p q 0 j = 1 := by
  simp [f, (b_isBinary p q).zero]

private theorem split_range (g : ℕ → ℤ) (m : ℕ) :
    (∑ k ∈ Finset.range (m * 2), g k) =
      (∑ k ∈ Finset.range m, g (2 * k)) +
      (∑ k ∈ Finset.range m, g (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (m + 1) * 2 = m * 2 + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ _ m, Finset.sum_range_succ _ m, Nat.mul_comm m 2]
    ring

/-- Contribution of the odd indices before scaling. -/
private def oddSum (p q : ℤ) (n j : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (2 ^ n), b p q (2 ^ j * (2 * k + 1))

private theorem split_f (p q : ℤ) (n j : ℕ) :
    f p q (n + 1) j = f p q n (j + 1) + oddSum p q n j := by
  unfold f oddSum
  rw [pow_succ, split_range]
  simp only [pow_succ, mul_assoc]

theorem f_zero (p q : ℤ) (n : ℕ) :
    f p q (n + 1) 0 = f p q n 1 + f p q n 0 := by
  rw [split_f]
  simp [oddSum, f, (b_isBinary p q).odd]

/-- Removing the low bit from `2^j * (2*k+1)` gives `2^(j+1) * k`. -/
private theorem odd_term (p q : ℤ) (j k : ℕ) :
    b p q (2 ^ (j + 1) * (2 * k + 1)) =
      p * b p q (2 ^ j * (2 * k + 1)) + q * b p q (2 ^ (j + 1) * k) := by
  have hp : 0 < (2 : ℕ) ^ j * (2 * k + 1) :=
    Nat.mul_pos (pow_pos (by decide) j) (Nat.succ_pos _)
  have hs : 2 ^ j * (2 * k + 1) - 2 ^ j = 2 ^ (j + 1) * k := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel, pow_succ, mul_assoc]
  rw [show 2 ^ (j + 1) * (2 * k + 1) = 2 * (2 ^ j * (2 * k + 1)) by ring,
    (b_isBinary p q).even _ hp, lowbit_pow_mul_odd, hs]

private theorem odd_step (p q : ℤ) (n j : ℕ) :
    oddSum p q n (j + 1) = p * oddSum p q n j + q * f p q n (j + 1) := by
  unfold oddSum f
  simp only [odd_term, Finset.sum_add_distrib, Finset.mul_sum]

theorem f_step (p q : ℤ) (n j : ℕ) :
    f p q (n + 1) (j + 1) =
      f p q n (j + 2) + p * f p q (n + 1) j + (q - p) * f p q n (j + 1) := by
  rw [split_f p q n (j + 1), odd_step, split_f p q n j]
  ring

end Weighted
