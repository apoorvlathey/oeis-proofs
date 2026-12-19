import Weighted.Four

/-!
An external reader may replace every target by any sequence meeting
its independent enumerative coefficient recurrence.
-/
namespace Weighted
open Series Finset

def FirstReturn (r : ℕ → ℤ) : Prop :=
  r 0 = 1 ∧ ∀ n, r (n+1) = r n + ∑ i ∈ range (n+1), r i * r (n-i)

def CatalanRule (d : ℕ → ℤ) : Prop :=
  d 0 = 1 ∧ ∀ n, d (n+1) = ∑ i ∈ range (n+1), d i * d (n-i)

def Excursions (p : ℤ) (d h : ℕ → ℤ) : Prop :=
  h 0 = 1 ∧ ∀ n, h (n+1) = ∑ i ∈ range (n+1), p^i * d i * h (n-i)

def ByArity (y : Series) : Prop :=
  y.c 0 = 0 ∧ ∀ n : ℕ, 1 ≤ n →
    y.c n = (X + X*y).c n + ∑ i ∈ range (n-1), (y^(i+2)).c n

theorem schroeder_unique {r : ℕ → ℤ} (hr : FirstReturn r) : r = schroeder.c := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact hr.1.trans schroeder_zero.symm
    | succ n =>
      rw [hr.2, schroeder_succ, ih n (by omega)]
      apply congrArg (_ + ·)
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      rw [ih i (by omega), ih (n-i) (by omega)]

theorem cat_unique {d : ℕ → ℤ} (hd : CatalanRule d) : d = cat := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact hd.1.trans cat_zero.symm
    | succ n =>
      rw [hd.2, cat_succ]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      rw [ih i (by omega), ih (n-i) (by omega)]

theorem gen_unique {p : ℤ} {d h : ℕ → ℤ} (hd : CatalanRule d)
    (hh : Excursions p d h) : h = gen p := by
  rw [cat_unique hd] at hh
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact hh.1.trans (gen_zero p).symm
    | succ n =>
      rw [hh.2, gen_succ]
      refine sum_congr rfl fun i _ => ?_
      rw [ih (n-i) (by omega)]

theorem targets_exist :
    FirstReturn schroeder.c ∧ CatalanRule cat ∧ (∀ p, Excursions p cat (gen p)) ∧
    ByArity trees :=
  ⟨⟨schroeder_zero, schroeder_succ⟩, ⟨cat_zero, cat_succ⟩,
    fun p => ⟨gen_zero p, gen_succ p⟩, ⟨trees_zero, trees_arity⟩⟩

/-- Neither a target nor the binary recurrence is specified by reference to the other. -/
theorem from_recurrences
    (w21 w22 w31 w33 r d h k : ℕ → ℤ) (y : Series)
    (bw21 : IsBinary 2 1 w21) (bw22 : IsBinary 2 2 w22)
    (bw31 : IsBinary 3 1 w31) (bw33 : IsBinary 3 3 w33)
    (hr : FirstReturn r) (hd : CatalanRule d)
    (hh : Excursions 2 d h) (hk : Excursions 3 d k) (hy : ByArity y) (n : ℕ) :
    (∑ i ∈ range (2^n), w21 i) = r n ∧
    (∑ i ∈ range (2^n), w22 i) = (∑ i ∈ range (n+1), h i * h (n-i)) ∧
    (∑ i ∈ range (2^n), w31 i) = y.c (n+1) ∧
    (∑ i ∈ range (2^n), w33 i) = (∑ i ∈ range (n+1), k i * k (n-i)) := by
  rw [bw21.eq_b, bw22.eq_b, bw31.eq_b, bw33.eq_b,
      schroeder_unique hr, gen_unique hd hh, gen_unique hd hk,
      trees_arity_unique hy.1 hy.2]
  exact ⟨sum_21 n, sum_22 n, sum_31 n, sum_33 n⟩

end Weighted
