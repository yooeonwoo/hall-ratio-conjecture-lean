module

public import HallRatioConjecture.Bounds
import Mathlib.Tactic

@[expose] public section

namespace HallRatioConjecture
namespace Construction
open Finset SimpleGraph

/-- The next pentagon digit determines adjacency unless the digits coincide. -/
def step {V : Type} (G : SimpleGraph V) : SimpleGraph (Fin 5 × V) where
  Adj x y := (x.1 = y.1 ∧ G.Adj x.2 y.2) ∨
    (x.1 ≠ y.1 ∧ x.1 + 1 ≠ y.1 ∧ y.1 + 1 ≠ x.1)
  symm := ⟨fun _ _ h => h.elim (fun h => Or.inl ⟨h.1.symm, h.2.symm⟩)
    (fun h => Or.inr ⟨h.1.symm, h.2.2, h.2.1⟩)⟩
  loopless := ⟨fun _ => by simp⟩

def Word : ℕ → Type
  | 0 => Unit
  | n+1 => Fin 5 × Word n

instance wordFin : (n : ℕ) → Fintype (Word n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => letI := wordFin n; inferInstanceAs (Fintype (Fin 5 × Word n))

instance wordDec : (n : ℕ) → DecidableEq (Word n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n+1 => letI := wordDec n; inferInstanceAs (DecidableEq (Fin 5 × Word n))

def pent : (n : ℕ) → SimpleGraph (Word n)
  | 0 => ⊥
  | n+1 => step (pent n)

theorem word_card (n : ℕ) : Fintype.card (Word n) = 5 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => change Fintype.card (Fin 5 × Word n) = _; simp [ih, pow_succ, Nat.mul_comm]

variable {V : Type} [Fintype V] [DecidableEq V]

def slice (s : Finset (Fin 5 × V)) (i : Fin 5) := univ.filter (fun x => (i, x) ∈ s)

theorem slice_card (s : Finset (Fin 5 × V)) : s.card = ∑ i, (slice s i).card := by
  classical
  simpa [slice, sum_boole] using
    (Fintype.sum_prod_type (f := fun x : Fin 5 × V => if x ∈ s then (1 : ℕ) else 0))

private def tag (i : Fin 5) : V ↪ Fin 5 × V := ⟨Prod.mk i, fun _ _ h => congrArg Prod.snd h⟩

theorem pair_capacity (G : SimpleGraph V) (s : Finset (Fin 5 × V)) (i : Fin 5) :
    capacity G (slice s i) + capacity G (slice s (i+1)) ≤ capacity (step G) s := by
  classical
  let j := i+1
  have hij : i ≠ j := by dsimp [j]; fin_cases i <;> decide
  obtain ⟨a, ha, hia, ea⟩ := capacity_attained G (slice s i)
  obtain ⟨b, hb, hib, eb⟩ := capacity_attained G (slice s j)
  let A := a.map (tag i)
  let B := b.map (tag j)
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨v, _, rfl⟩ := mem_map.mp hx
    obtain ⟨w, _, h⟩ := mem_map.mp hy
    exact hij (congrArg Prod.fst h).symm
  have same (k : Fin 5) (t : Finset V) (ht : G.IsIndepSet t) :
      (step G).IsIndepSet (t.map (tag k) : Finset _) := by
    intro x hx y hy hn
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hx
    obtain ⟨w, hw, rfl⟩ := mem_map.mp hy
    intro h
    exact h.elim (fun e => ht hv hw (fun eq => hn (congrArg (tag k) eq)) e.2) (fun e => e.1 rfl)
  have cross {x y : Fin 5 × V} (hx : x ∈ A) (hy : y ∈ B) : ¬(step G).Adj x y := by
    obtain ⟨v, _, rfl⟩ := mem_map.mp hx
    obtain ⟨w, _, rfl⟩ := mem_map.mp hy
    intro h
    exact h.elim (fun e => hij e.1) (fun e => e.2.1 rfl)
  have indep : (step G).IsIndepSet ↑(A ∪ B) := by
    intro x hx y hy hn
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact same i a hia hx hy hn
    · exact cross hx hy
    · exact fun h => cross hy hx h.symm
    · exact same j b hib hx hy hn
  have sub (k : Fin 5) (t : Finset V) (ht : t ⊆ slice s k) : t.map (tag k) ⊆ s := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp (ht hv)).2
  have := le_capacity (step G) (union_subset (sub i a ha) (sub j b hb)) indep
  simpa [card_union_of_disjoint dis, A, B, ea, eb, j] using this

private theorem finite_support (t : Finset (Fin 5)) (h : ∀ i ∈ t, ∀ j ∈ t,
    i = j ∨ i+1 = j ∨ j+1 = i) : t.card ≤ 2 := by
  have claim : ∀ u : Finset (Fin 5), (∀ i ∈ u, ∀ j ∈ u, i = j ∨ i+1 = j ∨ j+1 = i) →
      u.card ≤ 2 := by decide
  exact claim t h

theorem indep_card (n : ℕ) (s : Finset (Word n)) (hs : (pent n).IsIndepSet s) :
    s.card ≤ 2 ^ n := by
  classical
  induction n with
  | zero => exact (s.card_le_univ.trans_eq (word_card 0))
  | succ n ih =>
    change Finset (Fin 5 × Word n) at s
    change (step (pent n)).IsIndepSet _ at hs
    let t := s.image Prod.fst
    have occupied : t.card ≤ 2 := by
      apply finite_support
      intro i hi j hj
      obtain ⟨⟨_, x⟩, hx, rfl⟩ := mem_image.mp hi
      obtain ⟨⟨_, y⟩, hy, rfl⟩ := mem_image.mp hj
      by_contra! h
      exact hs hx hy (fun e => h.1 (congrArg Prod.fst e)) (Or.inr h)
    have part (i : Fin 5) : (slice s i).card ≤ 2^n := by
      apply ih
      intro x hx y hy hh hadj
      exact hs (by simpa [slice] using hx : (i,x) ∈ s) (by simpa [slice] using hy : (i,y) ∈ s) (fun e => hh (congrArg Prod.snd e))
        (Or.inl ⟨rfl, hadj⟩)
    change @Finset.card (Fin 5 × Word n) s ≤ _
    rw [slice_card (V := Word n) s, ← sum_subset (s₁ := t) (subset_univ _) (by
      intro i _ hi
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      exact fun x hx => hi (mem_image.mpr ⟨(i,x), (mem_filter.mp hx).2, rfl⟩))]
    calc
      ∑ i ∈ t, (slice s i).card ≤ ∑ _i ∈ t, 2^n := sum_le_sum fun i _ => part i
      _ ≤ 2^(n+1) := by simpa [pow_succ, Nat.mul_comm] using Nat.mul_le_mul_right (2^n) occupied

end Construction
end HallRatioConjecture
