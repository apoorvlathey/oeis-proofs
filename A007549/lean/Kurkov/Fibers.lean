import Kurkov.History

/-!
# Exact block-maximum fibers

For a fixed target, count the choices extending each preceding history.
The histories with a prescribed target are counted by Kurkov's binary
weights before any summation by Hamming weight. No polynomial identities
are required.
-/

namespace Kurkov.Marks
open Finset

private theorem absent {m : ℕ} {s : Finset ℕ} (hs : s ⊆ range m) : m ∉ s :=
  fun h => (Nat.lt_irrefl m) (mem_range.mp (hs h))

private theorem distinct {m : ℕ} {s : Finset ℕ} (hs : m ∉ s) (t : Finset ℕ) :
    s ≠ insert m t := by
  intro e
  exact hs (by rw [e]; exact mem_insert_self _ _)

private theorem cancel_mark {m : ℕ} {s t : Finset ℕ} (hs : m ∉ s) (ht : m ∉ t) :
    insert m s = insert m t ↔ s = t := by
  constructor
  · intro e
    rw [← erase_insert hs, ← erase_insert ht, e]
  · exact congrArg (insert m)

/-- Contributions from preceding blocks with a specified old maximum.
Only positions absent in the target can have been erased. Extending the
index set from s to the whole range adds only zero terms. -/
private theorem erasures {m : ℕ} {s : Finset ℕ} (hs : s ⊆ range m) (t : Finset ℕ) :
    (∑ k : ↥s, if s.erase k.val = t then 1 else 0) =
      ∑ k ∈ range m, if k ∈ t then 0 else if s = insert k t then 1 else 0 := by
  rw [sum_coe_sort s (fun k => if s.erase k = t then 1 else 0)]
  trans ∑ k ∈ s, if k ∈ t then 0 else if s = insert k t then 1 else 0
  · refine sum_congr rfl fun k hk => ?_
    by_cases h : k ∈ t
    · have ne : s.erase k ≠ t := by
        intro e
        exact not_mem_erase k s (e.symm ▸ h)
      rw [if_neg ne, if_pos h]
    · simp only [if_neg h, erase_eq_iff_eq_insert hk h]
  · refine sum_subset hs fun k _ hk => ?_
    simp [distinct hk t]

/-- Number of choices leading from s to t. -/
private def routes (m : ℕ) (s t : Finset ℕ) :=
  ∑ c : Choice m s, if advance m s c = t then 1 else 0

private theorem routes_low {m : ℕ} {t : Finset ℕ} (ht : m ∉ t) (s : Finset ℕ) :
    routes m s t = if s = t then 1 else 0 := by
  have ne (a : Finset ℕ) : insert m a ≠ t := (distinct ht a).symm
  rw [routes, Fintype.sum_option, Fintype.sum_sum_type]
  simp [advance, ne]

private theorem routes_high {m : ℕ} {s t : Finset ℕ} (hs : s ⊆ range m) (ht : m ∉ t) :
    routes m s (insert m t) = (m+2) * (if s = t then 1 else 0) +
      ∑ k ∈ range m, if k ∈ t then 0 else if s = insert k t then 1 else 0 := by
  have he (k : ℕ) := cancel_mark (absent ((erase_subset k s).trans hs)) ht
  rw [routes, Fintype.sum_option, Fintype.sum_sum_type]
  simp only [advance, if_neg (distinct (absent hs) t), zero_add, cancel_mark (absent hs) ht,
    he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  rw [erasures hs t]

private def count (m : ℕ) (t : Finset ℕ) :=
  ∑ h : (stage m).H, if (stage m).marks h = t then 1 else 0

private theorem count_step (m : ℕ) (t : Finset ℕ) :
    count (m+1) t = ∑ h : (stage m).H, routes m ((stage m).marks h) t := by
  change (∑ h : Σ a : (stage m).H, Choice m ((stage m).marks a),
    if advance m ((stage m).marks h.1) h.2 = t then 1 else 0) = _
  rw [Fintype.sum_sigma]
  rfl

private theorem count_low {m : ℕ} {t : Finset ℕ} (ht : m ∉ t) :
    count (m+1) t = count m t := by
  rw [count_step]
  exact sum_congr rfl fun h _ => routes_low ht ((stage m).marks h)

private theorem count_high {m : ℕ} {t : Finset ℕ} (ht : m ∉ t) :
    count (m+1) (insert m t) = (m+2) * count m t +
      ∑ k ∈ range m, if k ∈ t then 0 else count m (insert k t) := by
  have step (h : (stage m).H) := routes_high (bounded m h) ht
  rw [count_step]
  simp_rw [step]
  rw [sum_add_distrib, ← mul_sum, sum_comm]
  refine congrArg ((m+2) * count m t + ·) ?_
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : k ∈ t <;> simp [hk, count]

private theorem bits_pad {m j : ℕ} (hj : j < 2^m) : bits (m+1) j = bits m j := by
  simp [bits, range_add_one, filter_insert, Nat.testBit_lt_two_pow hj]

private theorem bits_set {m j k : ℕ} (hk : k < m) (h : j.testBit k = false) :
    bits m (j + 2^k) = insert k (bits m j) := by
  ext i
  by_cases p : k = i
  · subst i; simp [bits, setBit h, hk]
  · simp [bits, setBit h, p, Ne.symm p]

private theorem bits_high {m j : ℕ} (hj : j < 2^m) :
    bits (m+1) (2^m + j) = insert m (bits m j) := by
  rw [Nat.add_comm (2^m) j, bits_set (Nat.lt_succ_self m) (Nat.testBit_lt_two_pow hj),
    bits_pad hj]

private theorem top_absent (m j : ℕ) : m ∉ bits m j := by simp [bits]

private theorem count_bits (m j : ℕ) (hj : j < 2^m) : count m (bits m j) = b j := by
  induction m generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    subst j
    change (∑ _ : Unit, if (∅ : Finset ℕ) = bits 0 0 then 1 else 0) = b 0
    simp [bits]
  | succ m ih =>
    by_cases small : j < 2^m
    · rw [bits_pad small, count_low (top_absent m j), ih j small]
    obtain ⟨r, hr, rfl⟩ : ∃ r < 2^m, j = 2^m + r := by
      rw [pow_succ] at hj
      exact ⟨j - 2^m, by omega, by omega⟩
    rw [bits_high hr, count_high (top_absent m r), ih r hr, high hr, liftSum]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    have km := mem_range.mp hk
    by_cases h : r.testBit k = false
    · have hn : k ∉ bits m r := by simp [bits, h]
      rw [if_neg hn, ← bits_set km h, ih _ (set_lt hr km h), h]
      simp
    · have h' : r.testBit k = true := by simpa using h
      simp [bits, km, h']

/-- A single binary weight counts one exact set of maxima, with the current
largest label left implicit. -/
theorem fiber (m j : ℕ) (hj : j < 2^m) :
    Fintype.card {h : (stage m).H // (stage m).marks h = bits m j} = b j := by
  rw [Fintype.card_subtype, card_filter]
  exact count_bits m j hj

/-- Each bounded mark set occurs at exactly one numerical index. -/
private theorem one_index (m : ℕ) (s : Finset ℕ) (hs : s ⊆ range m) :
    (∑ j ∈ range (2^m), if s = bits m j then 1 else 0) = 1 := by
  induction m generalizing s with
  | zero =>
    have : s = ∅ := by simpa using hs
    simp [this, bits]
  | succ m ih =>
    have sub : s.erase m ⊆ range m := by
      intro k hk
      obtain ⟨hne, hmem⟩ := mem_erase.mp hk
      have := mem_range.mp (hs hmem)
      exact mem_range.mpr (by omega)
    rw [pow_succ, Nat.mul_two, sum_range_add, ← sum_add_distrib]
    refine Eq.trans ?_ (ih _ sub)
    refine sum_congr rfl fun j hj => ?_
    rw [bits_pad (mem_range.mp hj), bits_high (mem_range.mp hj)]
    by_cases hm : m ∈ s
    · have hn : s ≠ bits m j := fun e => top_absent m j (e ▸ hm)
      simp only [if_neg hn, zero_add, erase_eq_iff_eq_insert hm (top_absent m j)]
    · rw [if_neg (distinct hm (bits m j)), add_zero, erase_eq_of_not_mem hm]

/-- The sum formula by partitioning the history type into the exact fibers. -/
theorem total (m : ℕ) : Fintype.card (stage m).H = ∑ j ∈ range (2^m), b j := by
  trans ∑ h : (stage m).H, ∑ j ∈ range (2^m),
      if (stage m).marks h = bits m j then 1 else 0
  · have h1 (h : (stage m).H) := one_index m _ (bounded m h)
    simp_rw [h1]
    simp
  · rw [sum_comm]
    exact sum_congr rfl fun j hj => count_bits m j (mem_range.mp hj)

end Kurkov.Marks
