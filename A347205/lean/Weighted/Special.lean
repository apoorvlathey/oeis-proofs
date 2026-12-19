import Weighted.Kernel
import Weighted.Catalan

/-!
# The two families of specializations
-/
namespace Weighted
open Series Finset

theorem diagonal_T (p : ℤ) : T p p = X * catAt p := by
  unfold T
  apply congrArg (fun a => X*a)
  symm
  apply root_unique
  linear_combination catAt_eq p

theorem diagonal (p : ℤ) : S p p = (genSeries p)^2 := by
  have e : T p p * (1-(p : Series)*T p p) = X := by
    simpa only [D, sub_self, zero_mul, sub_zero] using kernel p p
  have f : 1-X-(p : Series)*T p p = (1-(p : Series)*T p p)*(1-T p p) := by
    linear_combination e
  have hj := joint p p
  rw [f] at hj
  have hs : (1-T p p)^2*S p p = 1 := by
    apply Series.cancel (u := 1-(p : Series)*T p p) (by simp)
    linear_combination hj
  apply Series.cancel (u := (1-T p p)^2)
  · rw [sq]; simp
  rw [hs, ← mul_pow, diagonal_T, gen_eq, one_pow]

theorem q_one_aux (p : ℤ) : (1-T p 1)*(X*S p 1) = T p 1 := by
  have hk := kernel p 1
  simp only [D, Int.cast_one] at hk
  apply Series.cancel (u := 1-X-(p : Series)*T p 1) (by simp)
  linear_combination X * joint p 1 - hk

theorem q_one (p : ℤ) :
    X*S p 1 * (1-((p : Series)-1)*(X*S p 1)) =
      X*(1+X*S p 1)*(1+(2-(p : Series))*(X*S p 1)) := by
  have hk := kernel p 1
  simp only [D, Int.cast_one] at hk
  let r := X*S p 1
  have e : T p 1 * (1+r) = r := by
    dsimp only [r]
    linear_combination -q_one_aux p
  have key : T p 1*(1+r)*((1+r)-(p : Series)*(T p 1*(1+r))-
      (1-(p : Series))*X*(1+r)) = X*(1+r)^2 := by
    linear_combination (1+r)^2 * hk
  rw [e] at key
  dsimp only [r] at key
  linear_combination key

/-- A006318 via its published first-return recurrence. -/
def schroeder : Series := root 1 1

theorem schroeder_eq : schroeder = 1 + X*schroeder + X*schroeder^2 := by
  unfold schroeder
  linear_combination root_eq 1 1

@[simp] theorem schroeder_zero : schroeder.c 0 = 1 := by
  have e := congrArg (fun a : Series => a.c 0) schroeder_eq
  simpa using e

theorem schroeder_succ (n : ℕ) : schroeder.c (n+1) = schroeder.c n +
    ∑ i ∈ range (n+1), schroeder.c i * schroeder.c (n-i) := by
  have e := congrArg (fun a : Series => a.c (n+1)) schroeder_eq
  simp only [add_c,one_succ,zero_add,X_mul_succ] at e
  rwa [sq, mul_c] at e

theorem schroeder_series : S 2 1 = schroeder := by
  have h := q_one 2
  simp only [Int.cast_ofNat] at h
  apply root_unique
  apply X_cancel
  linear_combination h

theorem tree_equation : X*S 3 1 = X + (2-X)*(X*S 3 1)^2 := by
  have h := q_one 3
  simp only [Int.cast_ofNat] at h
  linear_combination h

end Weighted
