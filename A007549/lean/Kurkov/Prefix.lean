import Kurkov.Adjacency

namespace Kurkov.Graph
open Finset
variable {g h : Net} {n i j : ℕ} {s : Finset ℕ}

/-- Only rows below n can be read by a test on the first n vertices. -/
def Agree (g h : Net) (n : ℕ) := ∀ i < n, g i = h i

theorem Agree.symm (a : Agree g h n) : Agree h g n := fun i hi => (a i hi).symm

theorem Agree.le (a : Agree g h n) (l : i ≤ n) : Agree g h i :=
  fun _ hi => a _ (hi.trans_le l)

theorem Agree.clique (a : Agree g h n) : Clique g n s ↔ Clique h n s := by
  constructor
  · rintro ⟨b,c⟩
    refine ⟨b, fun i hi j hj ij => ?_⟩
    rw [← a j (mem_range.mp (b hj))]
    exact c i hi j hj ij
  · rintro ⟨b,c⟩
    refine ⟨b, fun i hi j hj ij => ?_⟩
    rw [a j (mem_range.mp (b hj))]
    exact c i hi j hj ij

theorem Agree.block (a : Agree g h n) : Block g n s ↔ Block h n s := by
  unfold Block
  simp only [a.clique]

theorem Agree.allowed (a : Agree g h n) : Allowed g n s ↔ Allowed h n s := by
  rw [Allowed, Allowed, a.block]

theorem Allowed.subset (a : Allowed g n s) : s ⊆ range n := by
  rcases a with ⟨p,hp,rfl⟩ | b
  · exact singleton_subset_iff.mpr (mem_range.mpr hp)
  · exact b.2.1.1

def cut (g : Net) (n : ℕ) : Net := fun i => if i < n then g i else ∅
def append (g : Net) (n : ℕ) (s : Finset ℕ) : Net := fun i => if i = n then s else g i

theorem cut_agree (g : Net) (n : ℕ) : Agree (cut g n) g n :=
  fun _ hi => if_pos hi

theorem append_agree (g : Net) (n : ℕ) (s : Finset ℕ) :
    Agree (append g n s) g n := fun _ hi => if_neg hi.ne

@[simp] theorem append_last (g : Net) (n : ℕ) (s : Finset ℕ) :
    append g n s n = s := if_pos rfl

theorem Good.cut (hg : Good g (n+1)) : Good (cut g n) n := by
  refine ⟨fun _ hi => if_neg (not_lt.mpr hi), ?_, ?_⟩
  · intro i hi
    rw [cut_agree g n i hi]
    exact hg.2.1 i (by omega)
  · intro i hi pi
    rw [cut_agree g n i hi, ((cut_agree g n).le hi.le).allowed]
    exact hg.2.2 i (by omega) pi

theorem Good.append (hg : Good g n) (a : Allowed g n s) :
    Good (append g n s) (n+1) := by
  have e := append_agree g n s
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    simp [Graph.append, show i ≠ n by omega, hg.1 i (by omega)]
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · rw [e i h]; exact hg.2.1 i h
    · rw [append_last]; exact a.subset
  · intro i hi pi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · rw [e i h, (e.le h.le).allowed]
      exact hg.2.2 i h pi
    · rw [append_last, e.allowed]; exact a

theorem Good.cut_append (hg : Good g n) (s : Finset ℕ) : Graph.cut (Graph.append g n s) n = g := by
  funext i
  by_cases hi : i < n
  · rw [cut_agree _ _ i hi, append_agree _ _ _ i hi]
  · simp [Graph.cut, hi, hg.1 i (by omega)]

theorem Good.append_cut (hg : Good g (n+1)) : Graph.append (Graph.cut g n) n (g n) = g := by
  funext i
  by_cases hi : i < n
  · rw [append_agree _ _ _ i hi, cut_agree _ _ i hi]
  by_cases e : i = n
  · subst i; exact append_last _ _ _
  simp [Graph.append, Graph.cut, e, hi, hg.1 i (by omega)]

theorem Good.lower (hg : Good g n) (e : i ∈ g j) : i < j := by
  by_cases hj : j < n
  · exact mem_range.mp (hg.2.1 j hj e)
  simp [hg.1 j (by omega)] at e

theorem Good.adj (hg : Good g n) (ij : i < j) : Adj g i j ↔ i ∈ g j := by
  exact or_iff_left_of_imp fun h => False.elim (ij.asymm (hg.lower h))

theorem Good.ext (hg : Good g n) (hh : Good h n)
    (e : ∀ i j, Adj g i j ↔ Adj h i j) : g = h := by
  funext j
  ext i
  by_cases ij : i < j
  · rw [← hg.adj ij, ← hh.adj ij, e]
  · exact iff_of_false (fun a => ij (hg.lower a)) (fun a => ij (hh.lower a))

def empty : Net := fun _ => ∅

theorem one_good : Good empty 1 := by
  exact ⟨fun _ _ => rfl, fun _ _ => empty_subset _, fun _ h p => by omega⟩

theorem one_eq (hg : Good g 1) : g = empty := by
  funext i
  cases i with
  | zero => simpa [Graph.empty] using hg.2.1 0 (by decide)
  | succ i => exact hg.1 _ (by omega)

def edge : Net := append empty 1 {0}

theorem edge_good : Good edge 2 := one_good.append (Or.inl ⟨0, by decide, rfl⟩)

theorem two_eq (hg : Good g 2) : g = edge := by
  have h := hg.2.2 1 (by decide) (by decide)
  have u : g 1 = {0} := by
    rcases h with ⟨p,hp,e⟩ | b
    · rw [e, show p = 0 by omega]
    · have := card_le_card b.2.1.1
      rw [card_range] at this
      exact False.elim ((not_lt.mpr this) b.1)
  have e := hg.append_cut (n := 1)
  rw [one_eq (hg.cut (n := 1)), u] at e
  exact e.symm

end Kurkov.Graph
