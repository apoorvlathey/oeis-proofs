import Kurkov.Adjacency

/-!
# Maximal cliques and their greatest vertices

A clique with greatest vertex `v` lies in `col g v`. For a good graph this
column is itself a clique. When the new vertex is added, an old maximal
clique ceases to be maximal exactly when it is the new row.
-/

namespace Kurkov.Graph
open Finset

private theorem row_clique_nonempty {g : Net} {n v : ℕ} (hg : Good g n)
    (hv : v < n) (hp : 0 < v) : Clique g v (g v) ∧ (g v).Nonempty := by
  rcases hg.2.2 v hv hp with ⟨p, hlt, he⟩ | hb
  · rw [he]
    refine ⟨⟨singleton_subset_iff.mpr (mem_range.mpr hlt), ?_⟩, singleton_nonempty p⟩
    intro i hi j hj hij
    rw [mem_singleton.mp hi, mem_singleton.mp hj] at hij
    exact (lt_irrefl _ hij).elim
  · exact ⟨hb.2.1, card_pos.mp (lt_trans Nat.zero_lt_one hb.1)⟩

theorem le_of_mem_col {g : Net} {n i v : ℕ} (hg : Good g n) (hv : v < n)
    (hi : i ∈ col g v) : i ≤ v := by
  rcases mem_insert.mp hi with he | h
  · exact he.le
  · exact (mem_range.mp (hg.2.1 v hv h)).le

private theorem col_clique {g : Net} {n v : ℕ} (hg : Good g n)
    (hv : v < n) (hp : 0 < v) : Clique g n (col g v) := by
  refine ⟨fun _ hi => mem_range.mpr ((le_of_mem_col hg hv hi).trans_lt hv), ?_⟩
  intro i hi j hj hij
  have hil : i < v := hij.trans_le (le_of_mem_col hg hv hj)
  have hir : i ∈ g v := (mem_insert.mp hi).resolve_left hil.ne
  rcases mem_insert.mp hj with he | hj'
  · rw [he]
    exact hir
  · exact (row_clique_nonempty hg hv hp).1.2 i hir j hj' hij

private theorem subset_col_of_greatest {g : Net} {n v : ℕ} {s : Finset ℕ}
    (hc : Clique g n s) (hv : v ∈ s) (hle : ∀ i ∈ s, i ≤ v) : s ⊆ col g v := by
  intro i hi
  exact mem_insert.mpr ((hle i hi).eq_or_lt.imp_right (hc.2 i hi v hv))

/-- The most recently inserted vertex is the maximum of a block. -/
theorem col_block_last {g : Net} {n : ℕ} (hg : Good g (n+1)) (hn : 0 < n) :
    Block g (n+1) (col g n) := by
  have hlt := Nat.lt_succ_self n
  obtain ⟨i, hi⟩ := (row_clique_nonempty hg hlt hn).2
  have hil := mem_range.mp (hg.2.1 n hlt hi)
  refine ⟨one_lt_card.mpr ⟨i, mem_insert_of_mem hi, n, mem_insert_self _ _, hil.ne⟩,
    col_clique hg hlt hn, ?_⟩
  intro t ht hsub
  exact subset_col_of_greatest ht (hsub (mem_insert_self _ _))
    (fun _ hx => Nat.lt_succ_iff.mp (mem_range.mp (ht.1 hx)))

/-- Every block is the column of its greatest vertex, which is positive. -/
theorem block_rep {g : Net} {n : ℕ} {s : Finset ℕ} (hg : Good g n) (hb : Block g n s) :
    ∃ v, 0 < v ∧ v < n ∧ s = col g v := by
  have hs := card_pos.mp (lt_trans Nat.zero_lt_one hb.1)
  let v := s.max' hs
  have hv : v ∈ s := s.max'_mem hs
  have hp : 0 < v := lt_of_le_of_lt (Nat.zero_le _) (s.min'_lt_max'_of_card hb.1)
  have hn := mem_range.mp (hb.2.1.1 hv)
  have hsub := subset_col_of_greatest hb.2.1 hv (fun i hi => s.le_max' i hi)
  exact ⟨v, hp, hn, Finset.Subset.antisymm hsub (hb.2.2 _ (col_clique hg hn hp) hsub)⟩

/-- Distinct vertices have distinct columns. -/
theorem col_inj {g : Net} {n i j : ℕ} (hg : Good g n) (hi : i < n) (hj : j < n)
    (e : col g i = col g j) : i = j := by
  apply le_antisymm
  · apply le_of_mem_col hg hj
    rw [← e]
    exact mem_insert_self _ _
  · apply le_of_mem_col hg hi
    rw [e]
    exact mem_insert_self _ _

private theorem lift_clique {g : Net} {n : ℕ} {s : Finset ℕ} (hc : Clique g n s) :
    Clique g (n+1) s :=
  ⟨fun _ hi => mem_range.mpr ((mem_range.mp (hc.1 hi)).trans (Nat.lt_succ_self _)), hc.2⟩

/-- An old block survives an insertion exactly when the new row differs from it. -/
theorem block_step {g : Net} {n v : ℕ} (hg : Good g (n+1)) (hv : v < n) :
    Block g (n+1) (col g v) ↔ Block g n (col g v) ∧ g n ≠ col g v := by
  have hn := Nat.lt_succ_self n
  have hp : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hv
  have hs : col g v ⊆ range n := fun _ hi =>
    mem_range.mpr ((le_of_mem_col hg (hv.trans hn) hi).trans_lt hv)
  constructor
  · intro hb
    refine ⟨⟨hb.1, ⟨hs, hb.2.1.2⟩, fun t ht => hb.2.2 t (lift_clique ht)⟩, ?_⟩
    intro he
    have hsub : col g v ⊆ col g n := by
      rw [← he]
      exact subset_insert _ _
    have hr := hb.2.2 _ (col_clique hg hn hp) hsub
    exact (lt_irrefl n) (mem_range.mp (hs (hr (mem_insert_self _ _))))
  · rintro ⟨hb, hne⟩
    refine ⟨hb.1, lift_clique hb.2.1, ?_⟩
    intro t ht hsub
    by_cases h : n ∈ t
    · -- A larger clique containing n would put the entire old block in the new row.
      have hr : col g v ⊆ g n := fun i hi =>
        ht.2 i (hsub hi) n h (mem_range.mp (hs hi))
      have hr' := hb.2.2 _ (row_clique_nonempty hg hn hp).1 hr
      exact (hne (Finset.Subset.antisymm hr' hr)).elim
    · refine hb.2.2 t ⟨?_, ht.2⟩ hsub
      intro i hi
      have hil := Nat.lt_succ_iff.mp (mem_range.mp (ht.1 hi))
      exact mem_range.mpr (lt_of_le_of_ne hil (fun he => h (he ▸ hi)))

end Kurkov.Graph
