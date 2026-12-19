import Kurkov.Encoding
import Kurkov.Maxima
import Kurkov.Standard
import Kurkov.Fibers
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Kurkov's sum for graphs, by the exact sets of block maxima

The count is defined using shortest walks and maximal nonseparable sets. The
polynomial refinement is in a separate branch of the development.
-/

namespace Kurkov.Graph
open Finset Kurkov.Marks

/-- Use the same adjacency map, now with the distance and vertex-deletion tests. -/
noncomputable def graphEquiv (m : ℕ) :
    (stage m).H ≃ {g : Net // Increasing g (m+2)} :=
  (equiv m).trans (Equiv.subtypeEquiv (Equiv.refl _) (fun _ =>
    (increasing_iff_good (n := m+2) (by omega)).symm))

def Maximum (g : Net) (n v : ℕ) : Prop :=
  ∃ s, StandardBlock g n s ∧ v ∈ s ∧ ∀ i ∈ s, i ≤ v

theorem maximum_iff {g : Net} {n v : ℕ} (hg : Good g n) :
    Maximum g n v ↔ Block g n (col g v) := by
  rw [← isMaximum_iff hg]
  simp only [Maximum, IsMaximum, standardBlock_iff hg]

/-- In one-based labels, bit k tests label k+2. The final maximum is forced. -/
def HasMask (g : Net) (m j : ℕ) : Prop :=
  ∀ k < m, Maximum g (m+2) (k+1) ↔ j.testBit k = true

/-- The complete set, including the maximum left implicit by the bit word. -/
theorem maxima {g : Net} {m j : ℕ} (hg : Increasing g (m+2)) (hm : HasMask g m j)
    (v : ℕ) : Maximum g (m+2) v ↔ v = m+1 ∨ ∃ k ∈ bits m j, v = k+1 := by
  have good := (increasing_iff_good (by omega)).mp hg
  constructor
  · intro h
    have hb := (maximum_iff good).mp h
    have lt := mem_range.mp (hb.2.1.1 (mem_insert_self v (g v)))
    have pos : 0 < v := by
      obtain ⟨u,hu,lu,e⟩ := block_rep good hb
      rwa [col_inj good lt lu e]
    by_cases eq : v = m+1
    · exact Or.inl eq
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    have hk : k < m := by omega
    exact Or.inr ⟨k, mem_filter.mpr ⟨mem_range.mpr hk,(hm k hk).mp h⟩, rfl⟩
  · rintro (rfl | ⟨k,hk,rfl⟩)
    · exact (maximum_iff good).mpr (col_block_last good (Nat.succ_pos _))
    obtain ⟨lt,h⟩ := mem_filter.mp hk
    exact (hm k (mem_range.mp lt)).mpr h

theorem mask_iff (m j : ℕ) (h : (stage m).H) :
    (stage m).marks h = bits m j ↔ HasMask (build m h) m j := by
  have hg := build_matches m h
  constructor
  · intro e k hk
    rw [maximum_iff hg.1, ← hg.2 k hk, e]
    simp [bits, hk]
  · intro e
    ext k
    by_cases hk : k < m
    · rw [hg.2 k hk, ← maximum_iff hg.1, e k hk]
      simp [bits, hk]
    · have a : k ∉ (stage m).marks h := fun u => hk (mem_range.mp (bounded m h u))
      simp [bits, hk, a]

/-- Each individual summand counts adjacency structures with precisely
the required non-final maxima. -/
theorem fiber (m j : ℕ) (hj : j < 2^m) :
    Nat.card {g : {g : Net // Increasing g (m+2)} // HasMask g.val m j} = b j := by
  let e : {h : (stage m).H // (stage m).marks h = bits m j} ≃
      {g : {g : Net // Increasing g (m+2)} // HasMask g.val m j} :=
    Equiv.subtypeEquiv (graphEquiv m) (mask_iff m j)
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Marks.fiber m j hj]

noncomputable def blockNumber (g : Net) (n : ℕ) :=
  Nat.card {s : Finset ℕ // StandardBlock g n s}

theorem number_of_blocks (m : ℕ) (h : (stage m).H) :
    blockNumber (build m h) (m+2) = ((stage m).marks h).card + 1 := by
  have hg := build_matches m h
  simp only [blockNumber, standardBlock_iff hg.1]
  rw [← Nat.card_congr (markedBlockEquiv hg.1 (bounded m h) hg.2),
    Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe]

theorem blocks_of_mask {g : Net} {m j : ℕ} (hg : Increasing g (m+2)) (hm : HasMask g m j) :
    blockNumber g (m+2) = wt m j + 1 := by
  obtain ⟨h, rfl⟩ := build_surjective m g ((increasing_iff_good (by omega)).mp hg)
  rw [number_of_blocks, (mask_iff m j h).mpr hm, wt]

/-- Number of admissible adjacency matrices. Only positive n are used. -/
noncomputable def a (n : ℕ) := Nat.card {g : Net // Increasing g n}

theorem a_one : a 1 = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  exact ⟨⟨empty, (increasing_iff_good (by decide)).mpr one_good⟩,
    fun y => Subtype.ext (one_eq ((increasing_iff_good (by decide)).mp y.property))⟩

theorem total (m : ℕ) : a (m+2) = ∑ j ∈ range (2^m), b j := by
  rw [a, ← Nat.card_congr (graphEquiv m), Nat.card_eq_fintype_card, Marks.total]

/-- The July 2024 formula, including the initial term and original indexing. -/
theorem kurkov :
    a 1 = 1 ∧ ∀ n : ℕ, 1 < n → a n = ∑ j ∈ range (2^(n-2)), b j := by
  refine ⟨a_one, fun n hn => ?_⟩
  simpa only [Nat.sub_add_cancel hn] using total (n-2)

/-- The recurrence is imposed directly on an arbitrary sequence w. -/
theorem kurkov_original (w : ℕ → ℕ) (h0 : w 0 = 1)
    (hs : ∀ n, 0 < n → w n = (L n + 2) * w (f n) +
      ∑ k ∈ range (L n), (1 - R n k) * w (f n + 2 ^ k * (1 - R n k))) :
    a 1 = 1 ∧ ∀ n : ℕ, 1 < n → a n = ∑ j ∈ range (2 ^ (n-2)), w j := by
  rw [Kurkov.unique w h0 (fun n hn => hs n (Nat.pos_of_ne_zero hn))]
  exact kurkov

end Kurkov.Graph
