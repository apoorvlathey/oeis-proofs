import Kurkov.Uncut

/-!
# Connecting two earlier neighbors

Choose a smallest connected set joining two neighbors of v without v.
Adding v closes the path. The proof uses colorings, without choosing
an order on the path or making uniqueness assumptions about it.
-/

namespace Kurkov.Graph
open Finset

def Linked (g : Net) (s : Finset ℕ) : Prop :=
  ∀ P : ℕ → Prop, (∀ i ∈ s, ∀ j ∈ s, Adj g i j → (P i ↔ P j)) →
    ∀ i ∈ s, ∀ j ∈ s, (P i ↔ P j)

variable {g : Net} {n v x y : ℕ} {t : Finset ℕ}

theorem linked_prefix (lo : ∀ i < n, g i ⊆ range i)
    (pos : ∀ i < n, 0 < i → (g i).Nonempty) (hv : v ≤ n) : Linked g (range v) := by
  intro P e
  have toRoot (i : ℕ) (hi : i < v) : P i ↔ P 0 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases z : i = 0
      · rw [z]
      obtain ⟨u, hu⟩ := pos i (by omega) (by omega)
      have ui := mem_range.mp (lo i (by omega) hu)
      have uv : u < v := by omega
      exact (e i (mem_range.mpr hi) u (mem_range.mpr uv) (Or.inr hu)).trans (ih u ui uv)
  exact fun i hi j hj => (toRoot i (mem_range.mp hi)).trans (toRoot j (mem_range.mp hj)).symm

/-- Deleting whole color classes away from a possible cut vertex
preserves connectedness of the remaining side together with that vertex. -/
private theorem trim (ht : Linked g t) (p : ℕ) (A : ℕ → Prop) [DecidablePred A]
    (hp : A p) (he : ∀ i ∈ t, ∀ j ∈ t, i ≠ p → j ≠ p → Adj g i j → (A i ↔ A j)) :
    Linked g (t.filter A) := by
  intro Q e
  let R := fun i => if A i then Q i else Q p
  have edge : ∀ i ∈ t, ∀ j ∈ t, Adj g i j → (R i ↔ R j) := by
    intro i hi j hj h
    by_cases ai : A i
    · by_cases aj : A j
      · simpa only [R, if_pos ai, if_pos aj] using
          e i (mem_filter.mpr ⟨hi,ai⟩) j (mem_filter.mpr ⟨hj,aj⟩) h
      · have ip : i = p := by
          by_contra ne
          exact aj ((he i hi j hj ne (fun eq => aj (eq.symm ▸ hp)) h).mp ai)
        simp only [R, if_pos ai, if_neg aj, ip, if_pos hp]
    · by_cases aj : A j
      · have jp : j = p := by
          by_contra ne
          exact ai ((he i hi j hj (fun eq => ai (eq.symm ▸ hp)) ne h).mpr aj)
        simp only [R, if_neg ai, if_pos aj, jp, if_pos hp]
      · simp only [R, if_neg ai, if_neg aj]
  intro i hi j hj
  obtain ⟨hi,ai⟩ := mem_filter.mp hi
  obtain ⟨hj,aj⟩ := mem_filter.mp hj
  simpa only [R, if_pos ai, if_pos aj] using ht R edge i hi j hj

theorem close_path (ht : Linked g t) (hx : x ∈ t) (hy : y ∈ t)
    (xv : Adj g x v) (yv : Adj g y v) (vt : v ∉ t)
    (minimal : ∀ u ⊆ t, x ∈ u → y ∈ u → Linked g u → t.card ≤ u.card) :
    Uncut g (insert v t) := by
  classical
  intro p P e
  by_cases same : p = v
  · subst p
    rw [erase_insert vt] at e ⊢
    exact ht P e
  have vm : v ∈ (insert v t).erase p := mem_erase.mpr ⟨Ne.symm same, mem_insert_self _ _⟩
  have rest (i : ℕ) (hi : i ∈ t) (ip : i ≠ p) : i ∈ (insert v t).erase p :=
    mem_erase.mpr ⟨ip, mem_insert_of_mem hi⟩
  let A := fun i => i = p ∨ (P i ↔ P v)
  have mark (i : ℕ) (hi : i ∈ t) (a : Adj g i v) : A i := by
    by_cases ip : i = p
    · exact Or.inl ip
    exact Or.inr (e i (rest i hi ip) v vm a)
  have small : Linked g (t.filter A) := by
    apply trim ht p A (Or.inl rfl)
    intro i hi j hj ip jp a
    have ij := e i (rest i hi ip) j (rest j hj jp) a
    simp only [A, ip, jp, false_or, ij]
  have bound := minimal (t.filter A) (filter_subset _ _)
    (mem_filter.mpr ⟨hx,mark x hx xv⟩) (mem_filter.mpr ⟨hy,mark y hy yv⟩) small
  have all := eq_of_subset_of_card_le (filter_subset A t) bound
  have cp (i : ℕ) (hi : i ∈ (insert v t).erase p) : P i ↔ P v := by
    obtain ⟨ip, hi⟩ := mem_erase.mp hi
    rcases mem_insert.mp hi with rfl | h
    · rfl
    have h' : i ∈ t.filter A := by rwa [all]
    exact (mem_filter.mp h').2.resolve_left ip
  exact fun i hi j hj => (cp i hi).trans (cp j hj).symm

/-- A pair of lower neighbors and the new vertex lie on a common
nonseparable induced subgraph. -/
theorem path_subset (ht : Linked g t) (hx : x ∈ t) (hy : y ∈ t)
    (xv : Adj g x v) (yv : Adj g y v) (vt : v ∉ t) :
    ∃ u ⊆ insert v t, x ∈ u ∧ y ∈ u ∧ Uncut g u := by
  classical
  let B := fun k => ∃ s : Finset ℕ, s ⊆ t ∧ x ∈ s ∧ y ∈ s ∧ Linked g s ∧ s.card = k
  have hB : ∃ k, B k := ⟨_, t, Subset.rfl, hx, hy, ht, rfl⟩
  obtain ⟨s,st,xs,ys,hs,card⟩ := Nat.find_spec hB
  refine ⟨insert v s, insert_subset_insert v st, mem_insert_of_mem xs, mem_insert_of_mem ys,
    close_path hs xs ys xv yv (fun h => vt (st h)) ?_⟩
  intro u us xu yu hu
  rw [card]
  exact Nat.find_min' hB ⟨u, us.trans st, xu, yu, hu, rfl⟩

end Kurkov.Graph
