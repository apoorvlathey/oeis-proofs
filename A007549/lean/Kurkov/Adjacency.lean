import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators

/-!
# Adjacency matrices for increasing block graphs

Labels in this file start at zero. A row records the neighbours strictly
below its index. Rows beyond the vertex set are empty, so the representation
is unique. The prefix test is an intrinsic condition on the edge relation.
-/
namespace Kurkov.Graph
open Finset

abbrev Net := ℕ → Finset ℕ

def Adj (g : Net) (i j : ℕ) : Prop := i ∈ g j ∨ j ∈ g i

def col (g : Net) (v : ℕ) : Finset ℕ := insert v (g v)

def Clique (g : Net) (n : ℕ) (s : Finset ℕ) : Prop :=
  s ⊆ range n ∧ ∀ i ∈ s, ∀ j ∈ s, i < j → i ∈ g j

def Block (g : Net) (n : ℕ) (s : Finset ℕ) : Prop :=
  1 < s.card ∧ Clique g n s ∧ ∀ t, Clique g n t → s ⊆ t → t ⊆ s

def Allowed (g : Net) (n : ℕ) (s : Finset ℕ) : Prop :=
  (∃ p < n, s = {p}) ∨ Block g n s

def Good (g : Net) (n : ℕ) : Prop :=
  (∀ i, n ≤ i → g i = ∅) ∧ (∀ i < n, g i ⊆ range i) ∧
  ∀ i < n, 0 < i → Allowed g i (g i)

end Kurkov.Graph
