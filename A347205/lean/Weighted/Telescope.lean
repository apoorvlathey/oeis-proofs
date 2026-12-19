import Weighted.Binary
import Weighted.Fixed

/-!
# A direct telescoping proof of the symmetric identity

Evaluate each auxiliary polynomial at a series `G` as it is constructed.
The local identities hold for every `G`. Only the telescoping step needs
`G = X (1 + p G) (1 + q G)`. The proof uses the binary rules directly.
-/

namespace Weighted.Telescope
open Series Finset

private theorem double_lowbit (k : ℕ) (hk : 0 < k) :
    lowbit (2 * k) = 2 * lowbit k := by
  obtain ⟨hd, hm⟩ := v2_spec hk
  obtain ⟨hd', hm'⟩ := v2_spec (show 0 < 2 * k by omega)
  have he : v2 (2 * k) = v2 k + 1 := by
    apply Nat.le_antisymm
    · by_contra h
      have ht := (pow_dvd_pow (2 : ℕ) (Nat.lt_of_not_ge h)).trans hd'
      rw [pow_succ' 2 (v2 k + 1), Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at ht
      have := hm _ ht
      omega
    · apply hm'
      rw [pow_succ', Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
      exact hd
  unfold lowbit
  rw [he, pow_succ']

variable (p q : ℤ) (G : Series)

def A (r : ℤ) (z : Series) := 1 + ((r : Series) - 1) * z
def D : Series := (1 + (p : Series) * G) * (1 + (q : Series) * G)

/-- Repeatedly clear the lowest set bit until the input is zero. -/
def J (k : ℕ) : Series :=
  if k = 0 then 1
  else A p G * (b p q k : Series) + q * G * J (k - lowbit k)
termination_by k
decreasing_by
  have : 0 < lowbit k := pow_pos (by decide : 0 < (2 : ℕ)) _
  omega

theorem J_zero : J p q G 0 = 1 := by rw [J, if_pos rfl]

private theorem J_pos (k : ℕ) (hk : k ≠ 0) :
    J p q G k = A p G * (b p q k : Series) + q * G * J p q G (k - lowbit k) := by
  rw [J, if_neg hk]

theorem J_even (k : ℕ) :
    (1 + (p : Series) * G) * J p q G k =
      A p G * (b p q k : Series) + G * J p q G (2 * k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · rw [hk, mul_zero, J_zero, (b_isBinary p q).zero, Int.cast_one]
      unfold A
      ring
    have hp : 0 < k := Nat.pos_of_ne_zero hk
    have hl : 0 < lowbit k := pow_pos (by decide : 0 < (2 : ℕ)) _
    have hr := ih (k - lowbit k) (by omega)
    rw [J_pos p q G k hk, J_pos p q G (2 * k) (by omega),
      double_lowbit k hp, ← Nat.mul_sub, (b_isBinary p q).even k hp,
      Int.cast_add, Int.cast_mul, Int.cast_mul]
    calc
      _ = (1 + (p : Series) * G) * (A p G * (b p q k : Series)) +
          q * G * ((1 + (p : Series) * G) * J p q G (k - lowbit k)) := by ring
      _ = _ := by rw [hr]; ring

theorem J_odd (k : ℕ) :
    J p q G (2 * k + 1) = A p G * (b p q k : Series) + q * G * J p q G (2 * k) := by
  have hl : lowbit (2 * k + 1) = 1 := by simpa using lowbit_pow_mul_odd 0 k
  rw [J_pos p q G (2 * k + 1) (by omega), (b_isBinary p q).odd k, hl,
    Nat.add_sub_cancel]

theorem J_pair (k : ℕ) :
    D p q G * J p q G k = A p G * A q G * (b p q k : Series) +
      G * (J p q G (2 * k) + J p q G (2 * k + 1)) := by
  unfold D
  rw [mul_comm (1 + (p : Series) * G), mul_assoc, J_even, J_odd]
  unfold A
  ring

def L (n : ℕ) : Series := ∑ k ∈ range (2 ^ n), J p q G k

private theorem pairs (g : ℕ → Series) (m : ℕ) :
    (∑ k ∈ range (m * 2), g k) = ∑ k ∈ range m, (g (2 * k) + g (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (m + 1) * 2 = m * 2 + 1 + 1 by omega, sum_range_succ, sum_range_succ,
      ih, sum_range_succ _ m, Nat.mul_comm m 2, add_assoc]

theorem L_step (n : ℕ) :
    D p q G * L p q G n =
      A p G * A q G * ((∑ k ∈ range (2 ^ n), b p q k : ℤ) : Series) + G * L p q G (n + 1) := by
  unfold L
  rw [pow_succ, pairs, Int.cast_sum]
  simp only [mul_sum, J_pair]
  rw [sum_add_distrib]

/-- The generating series after discarding the first `n` binary rows. -/
private def suffix (n : ℕ) : Series :=
  ⟨fun j => ∑ k ∈ range (2 ^ (n + j)), b p q k⟩

private theorem suffix_step (n : ℕ) :
    suffix p q n =
      ((∑ k ∈ range (2 ^ n), b p q k : ℤ) : Series) + X * suffix p q (n + 1) := by
  ext j
  rw [C_cast]
  cases j with
  | zero => simp [suffix, Series.const]
  | succ j =>
    rw [add_c, X_mul_succ]
    simp [suffix, Series.const, show n + 1 + j = n + (j + 1) by omega]

/-- The discrepancy after row `n` is `X` times the next discrepancy.
Iteration therefore kills every coefficient. -/
theorem symmetric_formula
    (hg : G = X * (1 + (p : Series) * G) * (1 + (q : Series) * G)) :
    (1 + ((p : Series) - 1) * G) * (1 + ((q : Series) - 1) * G) *
      (⟨fun n => ∑ k ∈ range (2 ^ n), b p q k⟩ : Series) =
      (1 + (p : Series) * G) * (1 + (q : Series) * G) := by
  have hd : G = X * D p q G := by rw [mul_assoc] at hg; exact hg
  let E := fun n => D p q G * L p q G n - A p G * A q G * suffix p q n
  have step (n : ℕ) : E n = X * E (n + 1) := by
    unfold E
    have hL := L_step p q G n
    have hr : G * L p q G (n + 1) = X * D p q G * L p q G (n + 1) :=
      congrArg (· * L p q G (n + 1)) hd
    rw [hL, hr, suffix_step p q n]
    ring
  have h := sub_eq_zero.mp (vanishing X_zero E step 0)
  have h0 : L p q G 0 = 1 := by simp [L, J_zero]
  have hs : suffix p q 0 = (⟨fun n => ∑ k ∈ range (2 ^ n), b p q k⟩ : Series) := by
    ext n
    simp [suffix]
  rw [h0, mul_one, hs] at h
  exact h.symm

theorem swap (hg : G = X * (1 + (p : Series) * G) * (1 + (q : Series) * G)) (n : ℕ) :
    (∑ k ∈ range (2 ^ n), b p q k) = ∑ k ∈ range (2 ^ n), b q p k := by
  have hz : G.c 0 = 0 := by
    have hc := congrArg (fun a : Series => a.c 0) hg
    simpa using hc
  have h := symmetric_formula p q G hg
  have h' := symmetric_formula q p G (by rw [mul_right_comm]; exact hg)
  rw [mul_comm (1 + ((q : Series) - 1) * G), mul_comm (1 + (q : Series) * G)] at h'
  have eq := cancel (by simp [hz]) (h.trans h'.symm)
  exact congrArg (fun a : Series => a.c n) eq

/-- The auxiliary equation has a solution for all integer weights. -/
theorem exists_G : ∃ z : Series,
    z = X * (1 + (p : Series) * z) * (1 + (q : Series) * z) := by
  let u : Series := (p : Series) + q
  let v : Series := X * p * q
  refine ⟨X * root u v, ?_⟩
  calc
    _ = X * (1 + X * (u * root u v + v * (root u v) ^ 2)) :=
      congrArg (X * ·) (root_eq u v)
    _ = _ := by unfold u v; ring

theorem sum_swap (n : ℕ) :
    (∑ k ∈ range (2 ^ n), b p q k) = ∑ k ∈ range (2 ^ n), b q p k := by
  obtain ⟨z, hz⟩ := exists_G p q
  exact swap p q z hz n

end Weighted.Telescope
