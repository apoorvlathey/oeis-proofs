import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Binary positions in Kurkov's formula

Positions are numbered from the right starting at zero. The arithmetic
digit R agrees with Nat.testBit. The bounded support bits m j records
just the first m positions even when the word has leading zeroes.
-/
namespace Kurkov
open Finset

def L (n : ℕ) := Nat.log 2 n
def f (n : ℕ) := n - 2 ^ L n
def R (n k : ℕ) := n / 2 ^ k % 2

theorem digit (n k : ℕ) : R n k = (n.testBit k).toNat := by
  unfold R
  rw [Nat.testBit_to_div_mod]
  have h := Nat.mod_two_eq_zero_or_one (n / 2 ^ k)
  rcases h with h | h <;> simp [h]

theorem leading {m j : ℕ} (hj : j < 2 ^ m) : L (2 ^ m + j) = m := by
  apply Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right _ _)
  rw [pow_succ]
  omega

/-- Setting a zero bit by addition changes only that bit. -/
theorem setBit {j k : ℕ} (h : j.testBit k = false) (i : ℕ) :
    (j + 2 ^ k).testBit i = (decide (k = i) || j.testBit i) := by
  induction k generalizing j i with
  | zero =>
    rw [pow_zero]
    have he : j % 2 = 0 := Nat.mod_two_eq_zero_iff_testBit_zero.mpr h
    cases i with
    | zero => simp [Nat.testBit_zero, he, Nat.add_mod]
    | succ i =>
      have e : (j + 1) / 2 = j / 2 := by omega
      simp only [Nat.testBit_succ, e]
      simp
  | succ k ih =>
    rw [Nat.testBit_succ] at h
    cases i with
    | zero =>
      rw [Nat.add_comm, Nat.testBit_two_pow_add_gt (Nat.succ_pos k)]
      simp
    | succ i =>
      have e : (j + 2 ^ (k+1)) / 2 = j / 2 + 2 ^ k := by rw [pow_succ]; omega
      simp only [Nat.testBit_succ, e, Nat.succ.injEq]
      exact ih h i

theorem set_lt {m j k : ℕ} (hj : j < 2 ^ m) (hk : k < m)
    (h : j.testBit k = false) : j + 2 ^ k < 2 ^ m := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  have hji := Nat.testBit_lt_two_pow (hj.trans_le (Nat.pow_le_pow_right (by decide) hi))
  simp [setBit h, hji, show k ≠ i by omega]

theorem clear {r k : ℕ} (h : r.testBit k = true) :
    (r - 2 ^ k).testBit k = false ∧ r - 2 ^ k + 2 ^ k = r := by
  have e := Nat.sub_add_cancel (Nat.testBit_implies_ge h)
  refine ⟨?_, e⟩
  have p := Nat.testBit_two_pow_add_eq (r - 2 ^ k) k
  rw [Nat.add_comm, e, h] at p
  simpa using p.symm

/-- All set positions in the m-bit word, with leading zeroes allowed. -/
def bits (m j : ℕ) := (range m).filter fun k => j.testBit k = true
def wt (m j : ℕ) := (bits m j).card

theorem wt_set {m j k : ℕ} (hk : k < m) (h : j.testBit k = false) :
    wt m (j + 2 ^ k) = wt m j + 1 := by
  have e : bits m (j + 2 ^ k) = insert k (bits m j) := by
    ext i
    by_cases p : k = i
    · subst i; simp [bits, setBit h, hk]
    · simp [bits, setBit h, p, Ne.symm p]
  unfold wt
  rw [e, card_insert_of_not_mem]
  simp [bits, h]

theorem wt_pad {m j : ℕ} (hj : j < 2 ^ m) : wt (m+1) j = wt m j := by
  simp [wt, bits, range_add_one, filter_insert, Nat.testBit_lt_two_pow hj]

theorem wt_high {m j : ℕ} (hj : j < 2 ^ m) : wt (m+1) (2 ^ m + j) = wt m j + 1 := by
  rw [Nat.add_comm (2 ^ m) j, wt_set (Nat.lt_succ_self m) (Nat.testBit_lt_two_pow hj), wt_pad hj]

end Kurkov
