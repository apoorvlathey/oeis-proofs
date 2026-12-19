import Kurkov.Prefix
import Kurkov.Cliques
import Kurkov.History

/-!
# From insertion histories to adjacency and back

Vertex numbers here start at zero. A mark k records vertex k+1, which
has label k+2 in the one-based numbering used in the paper.
-/
namespace Kurkov.Graph
open Finset Kurkov.Marks

def Matches (g : Net) (m : ℕ) (s : Finset ℕ) :=
  Good g (m+2) ∧ ∀ k < m, k ∈ s ↔ Block g (m+2) (col g (k+1))

def rowFor (g : Net) (m : ℕ) (s : Finset ℕ) : Choice m s → Finset ℕ
  | none => col g (m+1)
  | some (.inl p) => {p.val}
  | some (.inr k) => col g (k.val+1)

variable {g : Net} {m : ℕ} {s : Finset ℕ}

theorem row_allowed (hg : Matches g m s) (sub : s ⊆ range m) (c : Choice m s) :
    Allowed g (m+2) (rowFor g m s c) := by
  rcases c with _ | (p | k)
  · exact Or.inr (col_block_last hg.1 (Nat.succ_pos _))
  · exact Or.inl ⟨p.val, p.isLt, rfl⟩
  · exact Or.inr ((hg.2 _ (mem_range.mp (sub k.property))).mp k.property)

private theorem no_singleton {n p : ℕ} {t : Finset ℕ} (b : Block g n t) :
    ({p} : Finset ℕ) ≠ t := by
  rintro rfl
  simpa using b.1

theorem row_injective (hg : Matches g m s) (sub : s ⊆ range m) :
    Function.Injective (rowFor g m s) := by
  have top := col_block_last hg.1 (Nat.succ_pos m)
  have lt (k : ↥s) := mem_range.mp (sub k.property)
  have b (k : ↥s) := (hg.2 _ (lt k)).mp k.property
  have diff (k : ↥s) : col g (m+1) ≠ col g (k.val+1) := by
    intro h
    have hk := lt k
    have := col_inj hg.1 (by omega) (by omega) h
    omega
  rintro (_ | (p | k)) (_ | (q | l)) e
  · rfl
  · exact (no_singleton top e.symm).elim
  · exact (diff l e).elim
  · exact (no_singleton top e).elim
  · have eq : p = q := Fin.ext (singleton_injective e)
    rw [eq]
  · exact (no_singleton (b l) e).elim
  · exact (diff k e.symm).elim
  · exact (no_singleton (b k) e.symm).elim
  · have hk := lt k
    have hl := lt l
    change col g (k.val+1) = col g (l.val+1) at e
    have eq : k = l := Subtype.ext (Nat.succ.inj (col_inj hg.1 (by omega) (by omega) e))
    rw [eq]

theorem row_surjective (hg : Matches g m s) {t : Finset ℕ} (ht : Allowed g (m+2) t) :
    ∃ c, rowFor g m s c = t := by
  rcases ht with ⟨p,hp,rfl⟩ | b
  · exact ⟨some (.inl ⟨p,hp⟩), rfl⟩
  obtain ⟨v,hv,hlt,rfl⟩ := block_rep hg.1 b
  cases v with
  | zero => omega
  | succ k =>
    by_cases eq : k = m
    · subst k; exact ⟨none,rfl⟩
    exact ⟨some (.inr ⟨k,(hg.2 k (by omega)).mpr b⟩), rfl⟩

theorem matches_step (hg : Matches g m s) (sub : s ⊆ range m) (c : Choice m s) :
    Matches (append g (m+2) (rowFor g m s c)) (m+1) (advance m s c) := by
  have next := hg.1.append (row_allowed hg sub c)
  refine ⟨next, fun k hk => ?_⟩
  have lv : k+1 < m+2 := by omega
  have ag := append_agree g (m+2) (rowFor g m s c)
  have ec : col (append g (m+2) (rowFor g m s c)) (k+1) = col g (k+1) := by
    rw [col, col, ag _ lv]
  rw [block_step next lv, ec, ag.block, append_last]
  have cur : Block g (m+2) (col g (k+1)) ↔ k = m ∨ k ∈ s := by
    by_cases e : k = m
    · subst k
      exact iff_of_true (col_block_last hg.1 (Nat.succ_pos m)) (Or.inl rfl)
    · rw [← hg.2 k (by omega), or_iff_right e]
  have same (i : ℕ) (hi : i ≤ m) : col g (i+1) = col g (k+1) ↔ i = k := by
    exact ⟨fun e => Nat.succ.inj (col_inj hg.1 (by omega) lv e), fun e => by rw [e]⟩
  rcases c with _ | (p | i)
  · simp only [advance, rowFor, cur, Ne, same m le_rfl]
    constructor
    · exact fun a => ⟨Or.inr a, (mem_range.mp (sub a)).ne'⟩
    · exact fun h => h.1.resolve_left (Ne.symm h.2)
  · simp only [advance, rowFor, mem_insert]
    exact ⟨fun h => ⟨cur.mpr h, no_singleton (cur.mpr h)⟩, fun h => cur.mp h.1⟩
  · have hi := mem_range.mp (sub i.property)
    simp only [advance, rowFor, mem_insert, mem_erase, cur, Ne, same i.val hi.le]
    constructor
    · rintro (rfl | ⟨hne,a⟩)
      · exact ⟨Or.inl rfl, hi.ne⟩
      · exact ⟨Or.inr a, Ne.symm hne⟩
    · rintro ⟨e | a, hne⟩
      · exact Or.inl e
      · exact Or.inr ⟨Ne.symm hne, a⟩

def build : (m : ℕ) → (stage m).H → Net
  | 0, _ => edge
  | m+1, h => append (build m h.1) (m+2)
      (rowFor (build m h.1) m ((stage m).marks h.1) h.2)

theorem build_matches (m : ℕ) (h : (stage m).H) :
    Matches (build m h) m ((stage m).marks h) := by
  induction m with
  | zero => exact ⟨edge_good, fun _ hk => by omega⟩
  | succ m ih => exact matches_step (ih h.1) (bounded m h.1) h.2


theorem build_injective (m : ℕ) : Function.Injective (build m) := by
  induction m with
  | zero =>
    change Function.Injective (fun _ : Unit => edge)
    exact fun _ _ _ => Subsingleton.elim _ _
  | succ m ih =>
    intro x y
    change Σ h : (stage m).H, Choice m ((stage m).marks h) at x y
    obtain ⟨h,c⟩ := x
    obtain ⟨l,d⟩ := y
    intro eq
    change append (build m h) (m+2) (rowFor (build m h) m ((stage m).marks h) c) =
      append (build m l) (m+2) (rowFor (build m l) m ((stage m).marks l) d) at eq
    have prev := congrArg (fun g => cut g (m+2)) eq
    dsimp only at prev
    rw [(build_matches m h).1.cut_append, (build_matches m l).1.cut_append] at prev
    obtain rfl := ih prev
    have last := congrFun eq (m+2)
    rw [append_last, append_last] at last
    obtain rfl := row_injective (build_matches m h) (bounded m h) last
    rfl

theorem build_surjective (m : ℕ) (g : Net) (hg : Good g (m+2)) :
    ∃ h, build m h = g := by
  induction m generalizing g with
  | zero => exact ⟨(), (two_eq hg).symm⟩
  | succ m ih =>
    obtain ⟨h,he⟩ := ih _ (hg.cut (n := m+2))
    have a : Allowed (build m h) (m+2) (g (m+2)) := by
      rw [he, (cut_agree g (m+2)).allowed]
      exact hg.2.2 _ (by omega) (by omega)
    obtain ⟨c,hc⟩ := row_surjective (build_matches m h) a
    refine ⟨(⟨h,c⟩ : Σ l : (stage m).H, Choice m ((stage m).marks l)), ?_⟩
    change append (build m h) (m+2) (rowFor (build m h) m ((stage m).marks h) c) = g
    rw [hc, he, hg.append_cut]

/-- A concrete adjacency matrix has exactly one insertion history. -/
noncomputable def equiv (m : ℕ) : (stage m).H ≃ {g : Net // Good g (m+2)} :=
  Equiv.ofBijective (fun h => ⟨build m h, (build_matches m h).1⟩) (by
    constructor
    · exact fun _ _ e => build_injective m (congrArg Subtype.val e)
    · rintro ⟨g,hg⟩
      obtain ⟨h,e⟩ := build_surjective m g hg
      exact ⟨h, Subtype.ext e⟩)

end Kurkov.Graph
