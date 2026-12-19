import Kurkov.Prefix

/-!
# Depth from the lower-neighbour rows

A path through lower neighbours can reach the root in exactly the prescribed
depth, and no edge changes depth by more than one. Thus the depths give
distances from the root, with labels increasing along every outward edge.
-/

namespace Kurkov.Graph
open Finset

/-- A depth function rooted at zero with a descending neighbour at every
positive vertex. Along edges the depth is nondecreasing in the label. -/
def Ranked (g : Net) (n : ℕ) : Prop :=
  ∃ d : ℕ → ℕ, d 0 = 0 ∧
    (∀ v < n, 0 < v → ∃ u ∈ g v, d u + 1 = d v) ∧
    ∀ v < n, ∀ u ∈ g v, d u ≤ d v ∧ d v ≤ d u + 1

/-- The least label in a legal row is a lower neighbour of every other
member of that row. -/
private theorem least_in_row {g : Net} {n : ℕ} {s : Finset ℕ} (a : Allowed g n s) :
    ∃ p ∈ s, ∀ u ∈ s, p = u ∨ p ∈ g u := by
  rcases a with ⟨p, _, rfl⟩ | b
  · exact ⟨p, mem_singleton_self p, fun _ hu => Or.inl (mem_singleton.mp hu).symm⟩
  · have hs : s.Nonempty := card_pos.mp (lt_trans Nat.zero_lt_one b.1)
    refine ⟨s.min' hs, s.min'_mem hs, fun u hu => ?_⟩
    exact (s.min'_le u hu).eq_or_lt.imp_right (b.2.1.2 _ (s.min'_mem hs) _ hu)

/-- The prefix test suffices to construct the depths. At each insertion,
put the new vertex one level above the least label in its row. -/
theorem Good.ranked {g : Net} {n : ℕ} (hg : Good g n) : Ranked g n := by
  induction n generalizing g with
  | zero =>
    exact ⟨fun _ => 0, rfl, fun _ hv => by omega, fun _ hv => by omega⟩
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      refine ⟨fun _ => 0, rfl, fun _ hv hp => by omega, ?_⟩
      intro v hv u hu
      have := hg.lower hu
      omega
    obtain ⟨d, hzero, hdown, hedges⟩ := ih hg.cut
    obtain ⟨p, hp, hleast⟩ := least_in_row (hg.2.2 n (Nat.lt_succ_self n) (by omega))
    let D : ℕ → ℕ := fun i => if i < n then d i else d p + 1
    have old (i : ℕ) (hi : i < n) : D i = d i := if_pos hi
    have last : D n = d p + 1 := if_neg (lt_irrefl _)
    refine ⟨D, (old 0 (by omega)).trans hzero, ?_, ?_⟩
    · intro v hv hvpos
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hv) with h | rfl
      · have ex := hdown v h hvpos
        rw [cut_agree g n v h] at ex
        obtain ⟨u, hu, he⟩ := ex
        exact ⟨u, hu, by rw [old u ((hg.lower hu).trans h), old v h, he]⟩
      · exact ⟨p, hp, by rw [old p (hg.lower hp), last]⟩
    · intro v hv u hu
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hv) with h | rfl
      · rw [old u ((hg.lower hu).trans h), old v h]
        exact hedges v h u (by rwa [cut_agree g n v h])
      · have hul := hg.lower hu
        rw [old u hul, last]
        rcases hleast u hu with rfl | hpu
        · omega
        · have bounds := hedges u hul p (by rwa [cut_agree g v u hul])
          omega

end Kurkov.Graph
