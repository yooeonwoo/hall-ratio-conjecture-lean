module

public import HallRatioConjecture.Defs
import Mathlib.Tactic

@[expose] public section

open Finset SimpleGraph
namespace HallRatioConjecture

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

noncomputable abbrev capacity (s : Finset V) := (G.induce (s : Set V)).indepNum

theorem le_capacity {s t : Finset V} (hst : t ⊆ s) (ht : G.IsIndepSet t) :
    t.card ≤ capacity G s := by
  classical
  let u := t.subtype (· ∈ s)
  have hu : (G.induce (s : Set V)).IsIndepSet (u : Set ↥s) := by
    intro x hx y hy hxy
    exact ht (by simpa [u] using hx) (by simpa [u] using hy) (Subtype.val_injective.ne hxy)
  simpa [u, Finset.filter_true_of_mem (fun x hx => hst hx)] using hu.card_le_indepNum

omit [Fintype V] [DecidableEq V] in
theorem capacity_attained (s : Finset V) :
    ∃ t ⊆ s, G.IsIndepSet t ∧ t.card = capacity G s := by
  classical
  obtain ⟨u, hu⟩ := (G.induce (s : Set V)).exists_isNIndepSet_indepNum
  refine ⟨u.map (Function.Embedding.subtype _), ?_, ?_, by simpa using hu.card_eq⟩
  · intro x hx
    obtain ⟨v, _, rfl⟩ := mem_map.mp hx
    exact v.property
  · intro x hx y hy hxy
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hx
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hy
    exact hu.isIndepSet hv hz (fun e => hxy (congrArg _ e))

theorem capacity_pos {s : Finset V} (hs : s.Nonempty) : 0 < capacity G s := by
  obtain ⟨v, hv⟩ := hs
  change 1 ≤ capacity G s
  simpa using le_capacity G (singleton_subset_iff.mpr hv) (show G.IsIndepSet (↑({v} : Finset V) : Set V) by simp [SimpleGraph.IsIndepSet])

private theorem weights_exist : G.fractionalColoringWeights.Nonempty := by
  classical
  let w (s : Finset V) : ℝ := if s.card = 1 then 1 else 0
  refine ⟨_, w, ⟨fun s => by dsimp [w]; split <;> norm_num, ?_, ?_⟩, rfl⟩
  · intro s hs
    obtain ⟨v, rfl⟩ := card_eq_one.mp (by by_contra hn; simp [w, hn] at hs : s.card = 1)
    simp [SimpleGraph.IsIndepSet]
  · intro v
    have := single_le_sum (f := w) (s := univ.filter (fun s : Finset V => v ∈ s))
      (fun s _ => by dsimp [w]; split <;> norm_num) (a := {v}) (by simp)
    simpa [w] using this

theorem dual_bound (d : V → ℝ) (hd : ∀ v, 0 ≤ d v)
    (hi : ∀ t : Finset V, G.IsIndepSet t → ∑ v ∈ t, d v ≤ 1) :
    ∑ v, d v ≤ G.fractionalChromaticNumber := by
  classical
  refine le_csInf (weights_exist G) ?_
  rintro _ ⟨w, hw, rfl⟩
  calc
    ∑ v, d v ≤ ∑ v, d v * (∑ t ∈ univ.filter (fun t : Finset V => v ∈ t), w t) :=
      sum_le_sum fun v _ => by simpa using mul_le_mul_of_nonneg_left (hw.cover v) (hd v)
    _ = ∑ t, (∑ v ∈ t, d v) * w t := by
      simp_rw [sum_filter, mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      rw [sum_mul]
      exact (sum_filter _ _).symm.trans (by simp)
    _ ≤ ∑ t, w t := sum_le_sum fun t _ => by
      by_cases h : w t = 0
      · simp [h]
      · simpa using mul_le_mul_of_nonneg_right (hi t (hw.indep t h)) (hw.nonneg t)

theorem hallRatio_upper {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ s : Finset V, (s.card : ℝ) ≤ b * capacity G s) : hallRatio G ≤ b := by
  classical
  apply Real.sSup_le
  · rintro _ ⟨s, hs, rfl⟩
    exact (div_le_iff₀ (by exact_mod_cast capacity_pos G hs)).mpr (h s)
  · exact hb

theorem hall_ratio_conjecture.variants.hallRatio_le_fractionalChromaticNumber
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    hallRatio G ≤ G.fractionalChromaticNumber := by
  classical
  apply Real.sSup_le
  · rintro _ ⟨s, hs, rfl⟩
    let d (v : V) : ℝ := if v ∈ s then (capacity G s : ℝ)⁻¹ else 0
    have hpos : (0 : ℝ) < capacity G s := by exact_mod_cast capacity_pos G hs
    have h := dual_bound G d (fun v => by dsimp [d]; positivity) (by
      intro t ht
      simp only [d, ← sum_filter, sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
      apply (div_le_one hpos).mpr
      exact_mod_cast le_capacity G (fun x hx => (mem_filter.mp hx).2)
        (fun _ hx _ hy hxy => ht (mem_filter.mp hx).1 (mem_filter.mp hy).1 hxy))
    simpa [d, ← sum_filter, div_eq_mul_inv] using h
  · simpa using dual_bound G (fun _ => 0) (by simp) (by simp)

end HallRatioConjecture
