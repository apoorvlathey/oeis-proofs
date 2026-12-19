import Kurkov.Uncut
import Kurkov.Cliques

/-!
# Blocks via vertex separation

A set that stays connected after any single deletion must be a clique
in a good graph. The proof removes the last vertex of each prefix.
Its earlier neighbors form a clique, so deleting it preserves this
connectivity condition on the remaining set.
-/

namespace Kurkov.Graph
open Finset
variable {g : Net} {n m : ℕ} {s t : Finset ℕ}

theorem Clique.uncut (hc : Clique g n s) : Uncut g s := by
  intro v P edge i hi j hj
  have is := mem_of_mem_erase hi
  have js := mem_of_mem_erase hj
  rcases lt_trichotomy i j with h | rfl | h
  · exact edge i hi j hj (Or.inl (hc.2 _ is _ js h))
  · exact Iff.rfl
  · exact edge i hi j hj (Or.inr (hc.2 _ js _ is h))

/-- If the sets have a common vertex left after any single deletion,
the two constant colors must coincide at such a vertex. -/
theorem Uncut.union (a : Uncut g s) (b : Uncut g t)
    (h : ∀ v : ℕ, ∃ k ∈ s.erase v, k ∈ t.erase v) : Uncut g (s ∪ t) := by
  intro v P edge
  obtain ⟨k, ks, kt⟩ := h v
  rw [erase_union_distrib] at edge ⊢
  have left := a v P (fun i hi j hj => edge i (mem_union_left _ hi) j (mem_union_left _ hj))
  have right := b v P (fun i hi j hj => edge i (mem_union_right _ hi) j (mem_union_right _ hj))
  have to_k (i) (hi : i ∈ s.erase v ∪ t.erase v) : P i ↔ P k := by
    rcases mem_union.mp hi with h1 | h2
    · exact left i h1 k ks
    · exact right i h2 k kt
  intro i hi j hj
  exact (to_k i hi).trans (to_k j hj).symm

private theorem earlier (hs : s ⊆ range (m+1)) : s.erase m ⊆ range m := by
  intro i hi
  obtain ⟨hne, hmem⟩ := mem_erase.mp hi
  have := mem_range.mp (hs hmem)
  exact mem_range.mpr (by omega)

private theorem earlier_clique (hg : Good g n) (hm : m < n) : Clique g m (g m) := by
  refine ⟨hg.2.1 _ hm, ?_⟩
  intro i hi j hj ij
  have mp : 0 < m := lt_of_le_of_lt (Nat.zero_le j) (hg.lower hj)
  rcases hg.2.2 m hm mp with ⟨p, _, h⟩ | b
  · rw [h] at hi hj
    exact (ij.ne ((mem_singleton.mp hi).trans (mem_singleton.mp hj).symm)).elim
  · exact b.2.1.2 i hi j hj ij

/-- Extend a coloring back to the last vertex. Its surviving neighbors
have the same color because they form a clique. -/
private theorem drop_last (hg : Good g n) (hs : s ⊆ range (m+1))
    (hu : Uncut g s) (row : Clique g m (g m)) : Uncut g (s.erase m) := by
  intro v P edge
  let Q (a : ℕ) := if a = m then
      ∃ i ∈ (s.erase m).erase v, Adj g i m ∧ P i
    else P a
  have old {i} (hi : i ∈ s.erase v) (ne : i ≠ m) : i ∈ (s.erase m).erase v := by
    obtain ⟨h, h'⟩ := mem_erase.mp hi
    exact mem_erase.mpr ⟨h, mem_erase.mpr ⟨ne, h'⟩⟩
  have on_row (i) (hi : i ∈ (s.erase m).erase v) (a : Adj g i m) : i ∈ g m :=
    (hg.adj (mem_range.mp (earlier hs (mem_of_mem_erase hi)))).mp a
  have same (i) (hi : i ∈ (s.erase m).erase v) (a : Adj g i m) : P i ↔ Q m := by
    simp only [Q, if_pos rfl]
    refine ⟨fun h => ⟨i, hi, a, h⟩, ?_⟩
    rintro ⟨j, hj, b, pj⟩
    have ir := on_row i hi a
    have jr := on_row j hj b
    rcases lt_trichotomy i j with h | rfl | h
    · exact (edge i hi j hj (Or.inl (row.2 _ ir _ jr h))).mpr pj
    · exact pj
    · exact (edge i hi j hj (Or.inr (row.2 _ jr _ ir h))).mpr pj
  have other {i} (ne : i ≠ m) : Q i ↔ P i := by simp [Q, ne]
  have extend : ∀ i ∈ s.erase v, ∀ j ∈ s.erase v, Adj g i j → (Q i ↔ Q j) := by
    intro i hi j hj a
    by_cases im : i = m
    · subst i
      by_cases jm : j = m
      · rw [jm]
      · rw [other jm]
        exact (same j (old hj jm) (a.elim Or.inr Or.inl)).symm
    · rw [other im]
      by_cases jm : j = m
      · subst j
        exact same i (old hi im) a
      · rw [other jm]
        exact edge i (old hi im) j (old hj jm) a
  intro i hi j hj
  have sub := erase_subset_erase v (erase_subset m s)
  have h := hu v Q extend i (sub hi) j (sub hj)
  rwa [other (mem_erase.mp (mem_of_mem_erase hi)).1,
       other (mem_erase.mp (mem_of_mem_erase hj)).1] at h

/-- If x is not adjacent to the last vertex m, some neighbor of m in s
survives each deletion. For deletions of x or m, use a neighbor obtained
by deleting a vertex outside s. -/
private theorem surviving_neighbor (hg : Good g n) (hs : s ⊆ range (m+1))
    (hu : Uncut g s) (hm : m ∈ s) {x : ℕ} (hx : x ∈ s) (xm : x < m) (hn : x ∉ g m)
    (v : ℕ) : ∃ k ∈ (s.erase m).erase v, k ∈ (g m).erase v := by
  let w := if v = m ∨ v = x then m+1 else v
  have mw : m ≠ w := by unfold w; split <;> omega
  have xw : x ≠ w := by unfold w; split <;> omega
  have supply : ∃ k ∈ s.erase w, k ∈ g m := by
    by_contra h
    have separated (i) (hi : i ∈ s.erase w) (a : Adj g i m) : i = m := by
      by_contra ne
      have lt := mem_range.mp (earlier hs (mem_erase.mpr ⟨ne, mem_of_mem_erase hi⟩))
      exact h ⟨i, hi, (hg.adj lt).mp a⟩
    have monochrome := hu w (· = m) (by
      intro i hi j hj a
      constructor
      · intro e
        subst i
        exact separated j hj (a.elim Or.inr Or.inl)
      · intro e
        subst j
        exact separated i hi a)
    exact xm.ne ((monochrome m (mem_erase.mpr ⟨mw, hm⟩) x (mem_erase.mpr ⟨xw, hx⟩)).mp rfl)
  obtain ⟨k, hk, a⟩ := supply
  have km := (hg.lower a).ne
  have kx : k ≠ x := fun e => hn (e ▸ a)
  have kv : k ≠ v := by
    have kw := (mem_erase.mp hk).1
    unfold w at kw
    split at kw <;> omega
  exact ⟨k, mem_erase.mpr ⟨kv, mem_erase.mpr ⟨km, mem_of_mem_erase hk⟩⟩,
    mem_erase.mpr ⟨kv, a⟩⟩

/-- Every vertex set surviving one deletion is complete. -/
theorem Good.clique_of_uncut (hg : Good g n) (hs : s ⊆ range n) (hu : Uncut g s) :
    Clique g n s := by
  suffices H : ∀ m ≤ n, ∀ t ⊆ range m, Uncut g t → Clique g m t from
    H n le_rfl s hs hu
  intro m
  induction m with
  | zero =>
    intro _ t ht _
    have : t = ∅ := by simpa using ht
    simp [this, Clique]
  | succ m ih =>
    intro h t ht u
    have row := earlier_clique hg (show m < n from h)
    have old := earlier ht
    have reduced := drop_last hg ht u row
    have c := ih (by omega) _ old reduced
    refine ⟨ht, ?_⟩
    intro i hi j hj ij
    have jm := mem_range.mp (ht hj)
    have il : i ∈ t.erase m := mem_erase.mpr ⟨by omega, hi⟩
    by_cases last : j = m
    · subst j
      by_contra hmiss
      have common := surviving_neighbor hg ht u hj hi ij hmiss
      rcases hg.2.2 m (by omega) (by omega) with ⟨p, _, e⟩ | b
      · obtain ⟨k, _, hkp⟩ := common p
        simp [e] at hkp
      · -- The union would be an old clique strictly containing the maximal row.
        have both := ih (by omega) _ (union_subset old row.1) (reduced.union row.uncut common)
        have sub := b.2.2 _ both (fun _ hk => mem_union_right _ hk)
        exact hmiss (sub (mem_union_left _ il))
    · exact c.2 i il j (mem_erase.mpr ⟨last, hj⟩) ij

/-- Maximal cliques of size at least two agree with maximal induced
subgraphs without a cut vertex, including bridges as two-vertex blocks. -/
theorem Good.block_iff_uncut (hg : Good g n) :
    Block g n s ↔ 1 < s.card ∧ s ⊆ range n ∧ Uncut g s ∧
      ∀ t, t ⊆ range n → Uncut g t → s ⊆ t → t ⊆ s := by
  constructor
  · rintro ⟨h, c, maxc⟩
    exact ⟨h, c.1, c.uncut, fun t ht hu => maxc t (hg.clique_of_uncut ht hu)⟩
  · rintro ⟨h, hs, hu, maxu⟩
    exact ⟨h, hg.clique_of_uncut hs hu, fun t c => maxu t c.1 c.uncut⟩

end Kurkov.Graph
