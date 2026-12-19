import Kurkov.Prefix

namespace Kurkov.Graph

/-- The induced graph remains connected after the deletion of any one
vertex. A subset is connected if every two-coloring constant across edges
is constant on the whole subset. Taking v outside s tests s itself. -/
def Uncut (g : Net) (s : Finset ℕ) : Prop :=
  ∀ v : ℕ, ∀ P : ℕ → Prop,
    (∀ i ∈ s.erase v, ∀ j ∈ s.erase v, Adj g i j → (P i ↔ P j)) →
    ∀ i ∈ s.erase v, ∀ j ∈ s.erase v, (P i ↔ P j)

end Kurkov.Graph
