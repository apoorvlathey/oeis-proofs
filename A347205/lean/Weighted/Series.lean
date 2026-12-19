import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
Formal integer series, constructed from finite Cauchy sums.
All equalities are extensional in their coefficients.
-/
namespace Weighted
open Finset

structure Series where
  c : ℕ → ℤ

namespace Series

@[ext] theorem ext {a b : Series} (h : ∀ n, a.c n = b.c n) : a = b := by
  cases a; cases b; exact congrArg mk (funext h)

def const (v : ℤ) : Series := ⟨fun n => if n = 0 then v else 0⟩
def scale (k : ℤ) (a : Series) : Series := ⟨fun n => k * a.c n⟩
def tail (a : Series) : Series := ⟨fun n => a.c (n+1)⟩

instance : Zero Series := ⟨⟨fun _ => 0⟩⟩
instance : One Series := ⟨const 1⟩
instance : Add Series := ⟨fun a b => ⟨fun n => a.c n + b.c n⟩⟩
instance : Neg Series := ⟨fun a => ⟨fun n => -a.c n⟩⟩
instance : Mul Series := ⟨fun a b => ⟨fun n =>
  ∑ k ∈ range (n+1), a.c k * b.c (n-k)⟩⟩

variable (a b d : Series) (n : ℕ)
@[simp] theorem zero_c : (0 : Series).c n = 0 := rfl
@[simp] theorem one_zero : (1 : Series).c 0 = 1 := rfl
@[simp] theorem one_succ : (1 : Series).c (n+1) = 0 := rfl
@[simp] theorem add_c : (a+b).c n = a.c n + b.c n := rfl
@[simp] theorem neg_c : (-a).c n = -a.c n := rfl
theorem mul_c : (a*b).c n = ∑ k ∈ range (n+1), a.c k * b.c (n-k) := rfl
@[simp] theorem mul_zero_c : (a*b).c 0 = a.c 0 * b.c 0 := by simp [mul_c]

theorem mul_succ : (a*b).c (n+1) = a.c 0 * b.c (n+1) + (tail a*b).c n := by
  rw [mul_c, sum_range_succ', add_comm, mul_c]
  simp [tail]

theorem const_mul (v : ℤ) : const v * a = scale v a := by
  ext k
  rw [mul_c]
  simp [const, scale]

private theorem mul_swap : a*b = b*a := by
  ext n
  rw [mul_c, mul_c]
  refine sum_bij (fun i _ => n-i) ?_ ?_ ?_ ?_
  · intro i hi; simp; omega
  · intro i hi j hj eq
    simp only [mem_range] at hi hj
    change n-i = n-j at eq
    omega
  · intro j hj
    simp only [mem_range] at hj
    exact ⟨n-j, mem_range.mpr (by omega), by change n-(n-j) = j; omega⟩
  · intro i hi
    simp only [mem_range] at hi
    rw [show n-(n-i) = i by omega, mul_comm]

private theorem mul_add_left : (a+b)*d = a*d+b*d := by
  ext n
  simp only [mul_c, add_c, add_mul, sum_add_distrib]

private theorem scale_mul (k : ℤ) : scale k a * b = scale k (a*b) := by
  ext n
  simp only [scale, mul_c, mul_assoc, mul_sum]

private theorem tail_mul : tail (a*b) = scale (a.c 0) (tail b) + tail a*b := by
  ext n; exact mul_succ a b n

private theorem mul_assoc_aux : a*b*d = a*(b*d) := by
  ext n
  induction n generalizing a b d with
  | zero => simp [mul_assoc]
  | succ n ih =>
    rw [mul_succ, tail_mul, mul_add_left, scale_mul, add_c, ih,
        mul_zero_c, mul_succ a (b*d), mul_succ b d]
    simp only [scale]
    ring

private theorem zero_times : (0 : Series)*a = 0 := by
  ext n; simp [mul_c]

private theorem one_times : (1 : Series)*a = a := by
  change const 1*a = a
  rw [const_mul]
  ext n; simp [scale]

instance : CommRing Series where
  add_assoc a b d := by ext n; simp only [add_c, add_assoc]
  zero_add a := by ext n; simp
  add_zero a := by ext n; simp
  add_comm a b := by ext n; simp only [add_c, add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext n; simp
  mul_assoc := mul_assoc_aux
  mul_comm := mul_swap
  zero_mul := zero_times
  mul_zero a := (mul_swap a 0).trans (zero_times a)
  one_mul := one_times
  mul_one a := (mul_swap a 1).trans (one_times a)
  right_distrib := mul_add_left
  left_distrib a b d := by rw [mul_swap, mul_add_left, mul_swap b a, mul_swap d a]

@[simp] theorem sub_c : (a-b).c n = a.c n - b.c n := rfl

theorem C_cast (v : ℤ) : (v : Series) = const v := by
  let h : ℤ →+* Series :=
    { toFun := const
      map_one' := rfl
      map_zero' := by ext k; simp [const]
      map_add' := by intro x y; ext k; cases k <;> simp [const]
      map_mul' := by intro x y; rw [const_mul]; ext k; cases k <;> simp [const, scale] }
  exact (map_intCast h v).symm

@[simp] theorem cast_mul_c (v : ℤ) : ((v : Series)*a).c n = v * a.c n := by
  rw [C_cast, const_mul]; rfl

def X : Series := ⟨fun k => if k = 1 then 1 else 0⟩
@[simp] theorem X_zero : X.c 0 = 0 := rfl
@[simp] theorem X_mul_succ : (X*a).c (n+1) = a.c n := by
  have e : tail X = 1 := by ext i; cases i <;> rfl
  rw [mul_succ, e, X_zero, zero_mul, zero_add, one_mul]

theorem X_cancel {u v : Series} (h : X*u = X*v) : u = v := by
  ext k
  simpa only [X_mul_succ] using congrArg (fun s : Series => s.c (k+1)) h

theorem shift (h : a.c 0 = 0) : a = X * tail a := by
  ext k; cases k with
  | zero => simp [h]
  | succ k => rw [X_mul_succ]; rfl

end Series
end Weighted
