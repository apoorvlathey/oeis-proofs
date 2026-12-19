import Kurkov.Binary
import Mathlib.Data.Fintype.BigOperators

/-!
# Histories indexed by the maxima of existing blocks

Stage m has m+2 vertices. Bit k stands for label k+2. The block of the
current largest label always exists, so we leave its maximum implicit.
-/
namespace Kurkov.Marks
open Finset

structure Layer where
  H : Type
  finite : Fintype H
  marks : H → Finset ℕ

attribute [instance] Layer.finite

/-- Extend the block of the current maximum, attach a leaf at p,
or enlarge a block with smaller maximum k+2. -/
abbrev Choice (m : ℕ) (s : Finset ℕ) := Option (Fin (m+2) ⊕ ↥s)

def advance (m : ℕ) (s : Finset ℕ) : Choice m s → Finset ℕ
  | none => s
  | some (.inl _) => insert m s
  | some (.inr k) => insert m (s.erase k.val)

def Layer.extend (S : Layer) (m : ℕ) : Layer where
  H := Σ h : S.H, Choice m (S.marks h)
  finite := inferInstance
  marks h := advance m (S.marks h.1) h.2

def stage : ℕ → Layer
  | 0 => ⟨Unit, inferInstance, fun _ => ∅⟩
  | m+1 => (stage m).extend m

theorem bounded (m : ℕ) (h : (stage m).H) : (stage m).marks h ⊆ range m := by
  induction m with
  | zero => exact empty_subset _
  | succ m ih =>
    change Σ h : (stage m).H, Choice m ((stage m).marks h) at h
    obtain ⟨g, c⟩ := h
    change advance m ((stage m).marks g) c ⊆ range (m+1)
    rw [range_add_one]
    have sub := ih g
    cases c with
    | none => exact sub.trans (subset_insert _ _)
    | some c =>
      cases c with
      | inl p => exact insert_subset_insert m sub
      | inr k => exact insert_subset_insert m ((erase_subset _ _).trans sub)

end Kurkov.Marks
