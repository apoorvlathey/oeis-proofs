import Weighted.Series

/-!
An elementary existence and uniqueness principle for coefficient recurrences.
A term multiplied by X gains one coefficient of agreement.
-/
namespace Weighted.Series
open Finset

def Agree (a b : Series) (n : ℕ) := ∀ i < n, a.c i = b.c i

variable {a b d e : Series} {n : ℕ}

theorem same (a : Series) (n : ℕ) : Agree a a n := fun _ _ => rfl

theorem Agree.add (h : Agree a b n) (k : Agree d e n) : Agree (a+d) (b+e) n := by
  intro i hi
  rw [add_c,add_c,h i hi,k i hi]

theorem Agree.mul (h : Agree a b n) (k : Agree d e n) : Agree (a*d) (b*e) n := by
  intro i hi
  rw [mul_c, mul_c]
  refine sum_congr rfl fun r hr => ?_
  have := mem_range.mp hr
  rw [h r (by omega), k (i-r) (by omega)]

theorem Agree.lift (h : Agree a b n) : Agree (X*a) (X*b) (n+1) := by
  intro i hi
  cases i with
  | zero => simp
  | succ i => rw [X_mul_succ, X_mul_succ, h i (by omega)]

theorem Agree.lift_mul (h : Agree a b n) (hd : d.c 0 = 0) :
    Agree (d*a) (d*b) (n+1) := by
  rw [shift d hd, mul_assoc, mul_assoc]
  exact ((same _ n).mul h).lift

theorem vanishing {r : Series} (hr : r.c 0 = 0) (E : ℕ → Series)
    (h : ∀ j, E j = r*E (j+1)) (j : ℕ) : E j = 0 := by
  have all (k : ℕ) (l : ℕ) : Agree (E l) 0 k := by
    induction k generalizing l with
    | zero => exact fun _ hl => by omega
    | succ k ih =>
      have a := (ih (l+1)).lift_mul hr
      rwa [mul_zero, ← h l] at a
  ext i
  exact all (i+1) j i (Nat.lt_succ_self _)

/-- Cancellation only needs the multiplier to have constant coefficient one. -/
theorem cancel {u : Series} (hu : u.c 0 = 1) (h : u*a = u*b) : a = b := by
  have h0 : (1-u).c 0 = 0 := by simp [hu]
  have eq : a-b = (1-u)*(a-b) := by rw [sub_mul, one_mul, mul_sub, h, sub_self, sub_zero]
  exact sub_eq_zero.mp (vanishing h0 (fun _ => a-b) (fun _ => eq) 0)

def step (u v a : Series) := 1 + X*(u*a + v*a^2)

theorem improve (u v : Series) (h : Agree a b n) :
    Agree (step u v a) (step u v b) (n+1) := by
  simp only [step, sq]
  exact (same 1 _).add (((same u n).mul h).add ((same v n).mul (h.mul h))).lift

def approx (u v : Series) : ℕ → Series
  | 0 => 0
  | i+1 => step u v (approx u v i)

def root (u v : Series) : Series := ⟨fun i => (approx u v (i+1)).c i⟩

variable (u v : Series)
theorem stable (m k : ℕ) (h : m ≤ k) : Agree (approx u v m) (approx u v k) m := by
  induction m generalizing k with
  | zero => exact fun _ hl => by omega
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k => exact improve u v (ih k (by omega))

theorem root_eq : root u v = 1 + X*(u*root u v + v*(root u v)^2) := by
  ext i
  have ag : Agree (approx u v i) (root u v) i := by
    intro k hk
    exact (stable u v (k+1) i hk k (Nat.lt_succ_self _)).symm
  exact improve u v ag i (Nat.lt_succ_self _)

theorem root_unique (h : a = 1 + X*(u*a + v*a^2)) : a = root u v := by
  have ag (i : ℕ) : Agree a (approx u v i) i := by
    induction i with
    | zero => exact fun _ hl => by omega
    | succ i ih =>
      have t := improve u v ih
      change Agree (1 + X*(u*a+v*a^2)) _ _ at t
      rw [← h] at t
      exact t
  ext i
  exact ag (i+1) i (Nat.lt_succ_self _)

end Weighted.Series
