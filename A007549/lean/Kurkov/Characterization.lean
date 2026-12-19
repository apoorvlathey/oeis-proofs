import Kurkov.Paths
import Kurkov.Depth
import Kurkov.Intrinsic

/-!
# From vertex deletion and root distances to the row test

The condition on subsets below says that every nonseparable induced
subgraph is complete. Testing all such subsets is equivalent to testing
the maximal ones, since every subset of a clique is itself a clique.
-/

namespace Kurkov.Graph
open Finset

def CompleteBlocks (g : Net) (n : ℕ) : Prop :=
  ∀ s ⊆ range n, Uncut g s → Clique g n s

variable {g : Net} {n : ℕ}

private theorem two_hubs {s : Finset ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s)
    (ab : a ≠ b) (ah : ∀ i ∈ s, a = i ∨ Adj g a i)
    (bh : ∀ i ∈ s, b = i ∨ Adj g b i) : Uncut g s := by
  intro p P e
  have hub : ∃ u ∈ s.erase p, ∀ i ∈ s, u = i ∨ Adj g u i := by
    by_cases h : a = p
    · subst p
      exact ⟨b, mem_erase.mpr ⟨Ne.symm ab,hb⟩, bh⟩
    exact ⟨a, mem_erase.mpr ⟨h,ha⟩, ah⟩
  obtain ⟨u,hu,h⟩ := hub
  have c (i : ℕ) (hi : i ∈ s.erase p) : P u ↔ P i := by
    rcases h i (mem_of_mem_erase hi) with eq | edge
    · rw [eq]
    · exact e u hu i hi edge
  exact fun i hi j hj => (c i hi).symm.trans (c j hj)

theorem CompleteBlocks.diamondFree (hc : CompleteBlocks g n) : DiamondFree g n := by
  intro w hw v hv b hb a ha ab av bv aw bw
  let s : Finset ℕ := {a,b,v,w}
  have sub : s ⊆ range n := by
    simp [s, insert_subset_iff, singleton_subset_iff, ha.trans hb, hb, hv.trans hw, hw]
  have un : Uncut g s := by
    apply two_hubs (a := a) (b := b) (by simp [s]) (by simp [s]) ha.ne
    · intro i hi
      simp only [s, mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ab
      · exact Or.inr av
      · exact Or.inr aw
    · intro i hi
      simp only [s, mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact Or.inr (ab.elim Or.inr Or.inl)
      · exact Or.inl rfl
      · exact Or.inr bv
      · exact Or.inr bw
  exact Or.inl ((hc s sub un).2 v (by simp [s]) w (by simp [s]) hv)

theorem good_of_ranked (off : ∀ i, n ≤ i → g i = ∅) (lo : ∀ i < n, g i ⊆ range i)
    (hr : Ranked g n) (hc : CompleteBlocks g n) : Good g n := by
  obtain ⟨d,_,down,_⟩ := hr
  have pos : ∀ i < n, 0 < i → (g i).Nonempty := by
    intro i hi hp
    obtain ⟨p,hp,_⟩ := down i hi hp
    exact ⟨p,hp⟩
  apply good_iff_intrinsic.mpr
  refine ⟨off, lo, ?_, hc.diamondFree⟩
  intro v hv vp
  have sub := lo v hv
  refine ⟨pos v hv vp, sub.trans (range_mono hv.le), ?_⟩
  intro x hx y hy xy
  obtain ⟨s, hs, xs, ys, un⟩ := path_subset (linked_prefix lo pos hv.le)
    (sub hx) (sub hy) (v := v) (Or.inl hx) (Or.inl hy) (by simp)
  have bound : insert v (range v) ⊆ range n := by
    rw [← range_add_one]
    exact range_mono hv
  exact (hc s (hs.trans bound) un).2 x xs y ys xy

end Kurkov.Graph
