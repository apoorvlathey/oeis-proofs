import Weighted.Kernel

/-!
# A symmetric parameterization of the generating function
-/
namespace Weighted
open Series
variable (p q : ℤ)

def G : Series := X * root ((p : Series)+q) ((p : Series)*q*X)

theorem G_eq : G p q = X*(1+(p : Series)*G p q)*(1+(q : Series)*G p q) := by
  unfold G
  linear_combination X * root_eq ((p : Series)+q) ((p : Series)*q*X)

theorem T_of_G : T p q = X*(1+(q : Series)*G p q) := by
  unfold T
  apply congrArg (fun a => X*a)
  symm
  apply root_unique
  linear_combination (q : Series) * G_eq p q

theorem joint_symmetric :
    (1+((p : Series)-1)*G p q)*(1+((q : Series)-1)*G p q)*S p q =
    (1+(p : Series)*G p q)*(1+(q : Series)*G p q) := by
  let U := 1+(p : Series)*G p q
  let V := 1+(q : Series)*G p q
  have e : U*T p q = G p q := by
    rw [T_of_G]; dsimp [U]; linear_combination -G_eq p q
  have u : U*(1-(p : Series)*T p q) = 1 := by
    dsimp [U] at *
    linear_combination -(p : Series) * e
  have a : 1+((p : Series)-1)*G p q = U*(1-T p q) := by
    dsimp [U] at *
    linear_combination e
  have b : 1+((q : Series)-1)*G p q = U*V*(1-X-(p : Series)*T p q) := by
    dsimp [U,V] at *
    linear_combination -(1+(q : Series)*G p q)*u - G_eq p q
  rw [a,b]
  change _ = U*V
  linear_combination U^2*V*joint p q + U*V*u

theorem symmetric : S p q = S q p := by
  have eq : G p q = G q p := by unfold G; rw [add_comm, mul_comm (p : Series) (q : Series)]
  have h := joint_symmetric q p
  rw [← eq, mul_comm (1+((q : Series)-1)*G p q),
    mul_comm (1+(q : Series)*G p q)] at h
  have hz : (G p q).c 0 = 0 := by simp [G]
  exact Series.cancel (by simp [hz]) ((joint_symmetric p q).trans h.symm)

/-- Subtract the two equations and cancel the factor with constant term one. -/
theorem G_unique {z : Series}
    (h : z = X * (1 + (p : Series) * z) * (1 + (q : Series) * z)) :
    z = G p q := by
  apply Series.cancel (u := 1 - X * ((p : Series) + q + (p : Series) * q * (z + G p q))) (by simp)
  linear_combination h - G_eq p q

theorem existsUnique_G :
    ∃! z : Series, z = X * (1 + (p : Series) * z) * (1 + (q : Series) * z) :=
  ⟨G p q, G_eq p q, fun _ h => G_unique p q h⟩

end Weighted
