import Kurkov.Cliques
import Kurkov.Prefix

/-!
# Reading the block maxima from the adjacency relation

The top vertex always contributes one block. The remaining blocks correspond
bijectively to marked positions, with position `k` recording vertex `k+1`
in the zero-based labelling.
-/

namespace Kurkov.Graph
open Finset

def IsMaximum (g : Net) (n v : ℕ) : Prop :=
  ∃ s, Block g n s ∧ v ∈ s ∧ ∀ i ∈ s, i ≤ v

theorem block_eq_col_of_max {g : Net} {n v : ℕ} {s : Finset ℕ} (hg : Good g n)
    (hs : Block g n s) (hv : v ∈ s) (hle : ∀ i ∈ s, i ≤ v) : s = col g v := by
  obtain ⟨w, _, hw, rfl⟩ := block_rep hg hs
  have e := le_antisymm (le_of_mem_col hg hw hv) (hle w (mem_insert_self _ _))
  rw [e]

/-- Distinct blocks cannot share a greatest vertex. -/
theorem block_eq_of_max {g : Net} {n v : ℕ} {s t : Finset ℕ} (hg : Good g n)
    (hs : Block g n s) (ht : Block g n t) (hvs : v ∈ s) (hvt : v ∈ t)
    (hls : ∀ i ∈ s, i ≤ v) (hlt : ∀ i ∈ t, i ≤ v) : s = t :=
  (block_eq_col_of_max hg hs hvs hls).trans (block_eq_col_of_max hg ht hvt hlt).symm

theorem isMaximum_iff {g : Net} {n v : ℕ} (hg : Good g n) :
    IsMaximum g n v ↔ Block g n (col g v) := by
  constructor
  · rintro ⟨s, hs, hv, hle⟩
    rwa [← block_eq_col_of_max hg hs hv hle]
  · intro hb
    have hv : v ∈ col g v := mem_insert_self _ _
    have hn := mem_range.mp (hb.2.1.1 hv)
    exact ⟨_, hb, hv, fun _ hi => le_of_mem_col hg hn hi⟩

variable {g : Net} {m : ℕ} {s : Finset ℕ}

/-- The unmarked top block is indexed by `none`, and `some k` names the
block with maximum `k+1`. -/
noncomputable def markedBlockEquiv (hg : Good g (m+2)) (sub : s ⊆ range m)
    (marks : ∀ k < m, k ∈ s ↔ Block g (m+2) (col g (k+1))) :
    Option ↥s ≃ {t : Finset ℕ // Block g (m+2) t} := by
  let vertex : Option ↥s → ℕ
    | none => m+1
    | some k => k.val+1
  have inj : Function.Injective vertex := by
    rintro (_ | i) (_ | j) e
    · rfl
    · have := mem_range.mp (sub j.property)
      change m+1 = j.val+1 at e
      omega
    · have := mem_range.mp (sub i.property)
      change i.val+1 = m+1 at e
      omega
    · exact congrArg some (Subtype.ext (Nat.succ.inj e))
  have hb : ∀ a, Block g (m+2) (col g (vertex a)) := by
    rintro (_ | k)
    · exact col_block_last hg (Nat.succ_pos m)
    · exact (marks k.val (mem_range.mp (sub k.property))).mp k.property
  have hlt : ∀ a, vertex a < m+2 := fun a =>
    mem_range.mp ((hb a).2.1.1 (mem_insert_self _ _))
  let f := fun a => (⟨col g (vertex a), hb a⟩ : {t : Finset ℕ // Block g (m+2) t})
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b e
    exact inj (col_inj hg (hlt a) (hlt b) (congrArg Subtype.val e))
  · rintro ⟨t, ht⟩
    obtain ⟨v, hp, hv, rfl⟩ := block_rep hg ht
    by_cases he : v = m+1
    · subst v
      exact ⟨none, rfl⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      have hk := (marks k (by omega)).mpr ht
      exact ⟨some ⟨k, hk⟩, rfl⟩

/-- The number of actual maximal cliques of size at least two. -/
theorem block_count (hg : Good g (m+2)) (sub : s ⊆ range m)
    (marks : ∀ k < m, k ∈ s ↔ Block g (m+2) (col g (k+1))) :
    @Fintype.card _ (Fintype.ofEquiv _ (markedBlockEquiv hg sub marks)) = s.card + 1 := by
  let e := markedBlockEquiv hg sub marks
  letI := Fintype.ofEquiv _ e
  exact (Fintype.card_congr e).symm.trans (by rw [Fintype.card_option, Fintype.card_coe])

end Kurkov.Graph
