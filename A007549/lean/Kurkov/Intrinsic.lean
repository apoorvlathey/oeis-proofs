import Kurkov.Prefix

/-!
# An adjacency test on the full vertex set

The lower neighbours of each nonroot vertex must form a nonempty clique,
and no four vertices may induce a diamond. Neither test refers to a
sequence of insertions or to maximal cliques in smaller graphs.
-/

namespace Kurkov.Graph
open Finset

/-- Two distinct common neighbours `v < w` of the endpoints of an edge
`a < b` are adjacent. Ordering each pair avoids repetitions. -/
def DiamondFree (g : Net) (n : ℕ) : Prop :=
  ∀ w < n, ∀ v < w, ∀ b < n, ∀ a < b,
    Adj g a b → Adj g a v → Adj g b v → Adj g a w → Adj g b w → Adj g v w

def Intrinsic (g : Net) (n : ℕ) : Prop :=
  (∀ i, n ≤ i → g i = ∅) ∧ (∀ i < n, g i ⊆ range i) ∧
  (∀ i < n, 0 < i → (g i).Nonempty ∧ Clique g n (g i)) ∧ DiamondFree g n

variable {g : Net} {n m a b v : ℕ} {s : Finset ℕ}

private theorem adj_flip (h : Adj g a b) : Adj g b a := h.elim Or.inr Or.inl

private theorem adj_in_clique (hc : Clique g n s) (ha : a ∈ s) (hb : b ∈ s)
    (hne : a ≠ b) : Adj g a b := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl (hc.2 a ha b hb h)
  · exact Or.inr (hc.2 b hb a ha h)

private theorem clique_add (hg : Good g n) (hc : Clique g m s) (hv : v < m)
    (ha : ∀ z ∈ s, z ≠ v → Adj g z v) : Clique g m (insert v s) := by
  refine ⟨insert_subset_iff.mpr ⟨mem_range.mpr hv, hc.1⟩, ?_⟩
  intro i hi j hj hij
  rcases mem_insert.mp hi with rfl | his
  · have hj' := (mem_insert.mp hj).resolve_left hij.ne'
    exact (hg.adj hij).mp (adj_flip (ha j hj' hij.ne'))
  rcases mem_insert.mp hj with rfl | hjs
  · exact (hg.adj hij).mp (ha i his hij.ne)
  · exact hc.2 i his j hjs hij

private theorem lower_clique (hg : Good g n) (hv : v < n) (hp : 0 < v) :
    (g v).Nonempty ∧ Clique g n (g v) := by
  have hr : g v ⊆ range n :=
    fun _ hi => mem_range.mpr ((hg.lower hi).trans hv)
  rcases hg.2.2 v hv hp with ⟨p, _, he⟩ | hb
  · refine ⟨⟨p, by simp [he]⟩, hr, ?_⟩
    intro i hi j hj hij
    rw [he, mem_singleton] at hi hj
    exact (hij.ne (hi.trans hj.symm)).elim
  · exact ⟨card_pos.mp (lt_trans Nat.zero_lt_one hb.1), hr, hb.2.1.2⟩

/-- Induct on the larger common neighbour. If the greatest of the four
vertices is an endpoint, its lower clique supplies the edge immediately.
Otherwise the maximality of the greatest vertex's row supplies it. -/
theorem Good.diamondFree (hg : Good g n) : DiamondFree g n := by
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro hw v hv b hb a hab eab eav ebv eaw ebw
    rcases lt_trichotomy b w with hbw | hbw | hwb
    · have ha := (hg.adj (hab.trans hbw)).mp eaw
      have hb' := (hg.adj hbw).mp ebw
      have row : Block g w (g w) := by
        rcases hg.2.2 w hw (by omega) with ⟨p, _, he⟩ | h
        · rw [he, mem_singleton] at ha hb'
          exact (hab.ne (ha.trans hb'.symm)).elim
        · exact h
      have all : ∀ z ∈ g w, z ≠ v → Adj g z v := by
        intro z hz hne
        by_cases hza : z = a
        · exact hza.symm ▸ eav
        by_cases hzb : z = b
        · exact hzb.symm ▸ ebv
        have eaz := adj_in_clique row.2.1 ha hz (Ne.symm hza)
        have ebz := adj_in_clique row.2.1 hb' hz (Ne.symm hzb)
        have hzw := hg.lower hz
        rcases lt_or_gt_of_ne hne with hzv | hvz
        · exact ih v hv (hv.trans hw) z hzv b hb a hab eab eaz ebz eav ebv
        · exact adj_flip (ih z hzw (hzw.trans hw) v hvz b hb a hab eab eav ebv eaz ebz)
      have hc := clique_add hg row.2.1 hv all
      exact (hg.adj hv).mpr (row.2.2 _ hc (subset_insert _ _) (mem_insert_self _ _))
    · subst b
      rcases ebw with h | h <;> exact (lt_irrefl _ (hg.lower h)).elim
    · have hc := (lower_clique hg hb (by omega)).2
      have h1 := (hg.adj (hv.trans hwb)).mp (adj_flip ebv)
      have h2 := (hg.adj hwb).mp (adj_flip ebw)
      exact adj_in_clique hc h1 h2 hv.ne

private theorem ordered_pair (hs : 1 < s.card) : ∃ a ∈ s, ∃ b ∈ s, a < b := by
  obtain ⟨a, ha, b, hb, hne⟩ := one_lt_card.mp hs
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨a, ha, b, hb, h⟩
  · exact ⟨b, hb, a, ha, h⟩

/-- If a lower clique of size at least two could be enlarged in the
prefix, an extra vertex and the current vertex would be nonadjacent
common neighbours of an edge in that clique. -/
theorem Intrinsic.good (h : Intrinsic g n) : Good g n := by
  obtain ⟨hoff, hbound, hrow, hd⟩ := h
  refine ⟨hoff, hbound, ?_⟩
  intro w hw hp
  obtain ⟨hne, hc⟩ := hrow w hw hp
  have hr := hbound w hw
  by_cases he : (g w).card = 1
  · obtain ⟨p, he⟩ := card_eq_one.mp he
    exact Or.inl ⟨p, mem_range.mp (hr (by simp [he])), he⟩
  have hcard := lt_of_le_of_ne (one_le_card.mpr hne) (Ne.symm he)
  obtain ⟨a, ha, b, hb, hab⟩ := ordered_pair hcard
  refine Or.inr ⟨hcard, ⟨hr, hc.2⟩, ?_⟩
  intro t ht hs v hv
  by_cases hmem : v ∈ g w
  · exact hmem
  have hvw := mem_range.mp (ht.1 hv)
  have eav := adj_in_clique ht (hs ha) hv (fun e => hmem (show v ∈ g w from e ▸ ha))
  have ebv := adj_in_clique ht (hs hb) hv (fun e => hmem (show v ∈ g w from e ▸ hb))
  have evw := hd w hw v hvw b (mem_range.mp (hc.1 hb)) a hab
    (adj_in_clique hc ha hb hab.ne) eav ebv (Or.inl ha) (Or.inl hb)
  exact evw.resolve_right (fun h => hvw.asymm (mem_range.mp (hbound v (hvw.trans hw) h)))

theorem good_iff_intrinsic {g : Net} {n : ℕ} : Good g n ↔ Intrinsic g n :=
  ⟨fun hg => ⟨hg.1, hg.2.1, fun _ hv hp => lower_clique hg hv hp, hg.diamondFree⟩,
    Intrinsic.good⟩

end Kurkov.Graph
