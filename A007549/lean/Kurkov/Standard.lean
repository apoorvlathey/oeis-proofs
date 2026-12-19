import Kurkov.Characterization
import Kurkov.Distances
import Kurkov.Separation
import Mathlib.Data.Finset.Powerset

/-!
# Increasing rooted connected graphs whose blocks are complete

This definition uses only adjacency, minimum walk lengths and vertex
deletion. In particular it makes no reference to the order of insertion,
to prefix maximality tests, to histories or to binary indices.
-/
namespace Kurkov.Graph
open Finset

/-- A maximal nonseparable induced subgraph of order at least two. -/
def StandardBlock (g : Net) (n : ℕ) (s : Finset ℕ) : Prop :=
  1 < s.card ∧ s ⊆ range n ∧ Uncut g s ∧
  ∀ t, t ⊆ range n → Uncut g t → s ⊆ t → t ⊆ s

/-- The root is vertex zero. Every vertex has a finite distance to the
root. On any edge the larger label has at least the smaller label's
distance, so labels strictly increase on every outward step. -/
def Increasing (g : Net) (n : ℕ) : Prop :=
  (∀ i, n ≤ i → g i = ∅) ∧ (∀ i < n, g i ⊆ range i) ∧
  (∃ d : ℕ → ℕ, (∀ v < n, IsDistance g n v (d v)) ∧
    (∀ v < n, ∀ u ∈ g v, d u ≤ d v)) ∧
  ∀ s, StandardBlock g n s → Clique g n s

variable {g : Net} {n : ℕ}

private theorem all_complete (hc : ∀ s, StandardBlock g n s → Clique g n s) :
    CompleteBlocks g n := by
  classical
  intro s hs hu
  refine ⟨hs, ?_⟩
  intro i hi j hj ij
  have big := one_lt_card.mpr ⟨i,hi,j,hj,ij.ne⟩
  let candidates := (range n).powerset.filter fun t => Uncut g t ∧ s ⊆ t
  have mem (t : Finset ℕ) : t ∈ candidates ↔ t ⊆ range n ∧ Uncut g t ∧ s ⊆ t := by
    simp only [candidates, mem_filter, mem_powerset]
  have ne : candidates.Nonempty := ⟨s, (mem s).mpr ⟨hs,hu,Subset.rfl⟩⟩
  obtain ⟨t,ht,largest⟩ := exists_max_image candidates Finset.card ne
  obtain ⟨ht,ut,st⟩ := (mem t).mp ht
  have block : StandardBlock g n t := by
    refine ⟨big.trans_le (card_le_card st), ht, ut, ?_⟩
    intro u bound un tu
    have e := eq_of_subset_of_card_le tu
      (largest u ((mem u).mpr ⟨bound,un,st.trans tu⟩))
    exact e.ge
  exact (hc t block).2 i (st hi) j (st hj) ij

theorem increasing_iff_good (hn : 0 < n) : Increasing g n ↔ Good g n := by
  constructor
  · rintro ⟨off,lo,hd,hc⟩
    exact good_of_ranked off lo ((ranked_iff_distances hn lo).mpr hd) (all_complete hc)
  · intro hg
    exact ⟨hg.1, hg.2.1, (ranked_iff_distances hn hg.2.1).mp hg.ranked,
      fun _ hb => hg.clique_of_uncut hb.2.1 hb.2.2.1⟩

theorem standardBlock_iff (hg : Good g n) (s : Finset ℕ) :
    StandardBlock g n s ↔ Block g n s := hg.block_iff_uncut.symm

end Kurkov.Graph
