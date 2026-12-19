import Kurkov.Depth

/-!
# Depths are shortest-walk lengths

Walks may use an undirected edge in either direction. The depth certificate
is equivalent to reachability from the root with distances nondecreasing
along edges from smaller to larger labels.
-/

namespace Kurkov.Graph
open Finset

/-- A walk from zero to vertex `v` of length `k`, with every vertex in
`range n`. The two indices are the endpoint and the length. -/
inductive RootWalk (g : Net) (n : ℕ) : ℕ → ℕ → Prop where
  | start (hn : 0 < n) : RootWalk g n 0 0
  | snoc {u v k : ℕ} (prev : RootWalk g n u k) (hv : v < n) (edge : Adj g u v) :
      RootWalk g n v (k + 1)

/-- A walk of this length exists and every walk to the same vertex
has at least this length. -/
def IsDistance (g : Net) (n v k : ℕ) : Prop :=
  RootWalk g n v k ∧ ∀ l, RootWalk g n v l → k ≤ l

variable {g : Net} {n v k : ℕ}

theorem RootWalk.end_lt (w : RootWalk g n v k) : v < n := by
  cases w with
  | start hn => exact hn
  | snoc _ hv _ => exact hv

private theorem RootWalk.last_step (w : RootWalk g n v k) (hv : 0 < v) :
    ∃ u l, RootWalk g n u l ∧ Adj g u v ∧ k = l + 1 := by
  cases w with
  | start _ => exact (lt_irrefl _ hv).elim
  | snoc prev _ e => exact ⟨_, _, prev, e, rfl⟩

/-- One step in either direction can raise the depth by at most one. -/
private theorem RootWalk.depth_le (w : RootWalk g n v k) {d : ℕ → ℕ} (hz : d 0 = 0)
    (edges : ∀ j < n, ∀ i ∈ g j, d i ≤ d j ∧ d j ≤ d i + 1) : d v ≤ k := by
  induction w with
  | start _ => exact hz.le
  | @snoc u v l prev hv e ih =>
    rcases e with e | e
    · exact (edges v hv u e).2.trans (Nat.succ_le_succ ih)
    · exact ((edges u prev.end_lt v e).1.trans ih).trans (Nat.le_succ _)

/-- The depth criterion characterizes increasing labels on all edges
directed away from the root. Edges within a level remain unrestricted. -/
theorem ranked_iff_distances (hn : 0 < n) (lo : ∀ i < n, g i ⊆ range i) :
    Ranked g n ↔ ∃ d : ℕ → ℕ, (∀ v < n, IsDistance g n v (d v)) ∧
      (∀ v < n, ∀ u ∈ g v, d u ≤ d v) := by
  constructor
  · rintro ⟨d, hz, down, edges⟩
    refine ⟨d, ?_, fun v hv u hu => (edges v hv u hu).1⟩
    intro v hv
    refine ⟨?_, fun _ w => w.depth_le hz edges⟩
    induction v using Nat.strong_induction_on with
    | h v ih =>
      by_cases h : v = 0
      · rw [h, hz]
        exact .start hn
      obtain ⟨u, hu, he⟩ := down v hv (Nat.pos_of_ne_zero h)
      have huv := mem_range.mp (lo v hv hu)
      rw [← he]
      exact .snoc (ih u huv (huv.trans hv)) hv (Or.inl hu)
  · rintro ⟨d, dist, mono⟩
    have step (u v : ℕ) (hu : u < n) (hv : v < n) (e : Adj g u v) :
        d v ≤ d u + 1 :=
      (dist v hv).2 _ (.snoc (dist u hu).1 hv e)
    refine ⟨d, Nat.eq_zero_of_le_zero ((dist 0 hn).2 _ (.start hn)), ?_, ?_⟩
    · intro v hv hvpos
      obtain ⟨u, l, w, e, he⟩ := (dist v hv).1.last_step hvpos
      have hu := w.end_lt
      have hmin := (dist u hu).2 l w
      have hstep := step u v hu hv e
      have heq : d u + 1 = d v := by omega
      refine ⟨u, ?_, heq⟩
      exact e.resolve_right (fun h => by have := mono u hu v h; omega)
    · intro v hv u hu
      exact ⟨mono v hv u hu, step u v ((mem_range.mp (lo v hv hu)).trans hv) hv (Or.inl hu)⟩

end Kurkov.Graph
