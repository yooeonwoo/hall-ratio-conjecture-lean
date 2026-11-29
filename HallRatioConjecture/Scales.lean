module

import Mathlib.Tactic
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace HallRatioConjecture.Construction
open Finset

theorem separated (k : ℕ) (hk : 0 < k) : ∃ p : ℕ → ℕ, Monotone p ∧
    ∀ i j, i < j → (k : ℝ)^2 * 2^(p i) * (9/10 : ℝ)^(p j) ≤ 1 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have small (a : ℕ) : ∃ m : ℕ, (9/10 : ℝ)^m < ((k : ℝ)^2 * 2^a)⁻¹ :=
    exists_pow_lt_of_lt_one (by positivity) (by norm_num)
  choose m hm using small
  let p : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun _ a => max a (m a))
  have step (i : ℕ) : p (i+1) = max (p i) (m (p i)) := rfl
  have mono : Monotone p := monotone_nat_of_le_succ fun i => (step i).symm ▸ le_max_left _ _
  refine ⟨p, mono, ?_⟩
  intro i j hij
  have hj : m (p i) ≤ p j := (le_max_right _ _).trans ((step i) ▸ mono (Nat.succ_le_of_lt hij))
  have hp := (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num) hj).trans_lt (hm (p i))
  have hpos : 0 < (k : ℝ)^2 * 2^(p i) := by positivity
  have := mul_lt_mul_of_pos_left hp hpos
  exact this.le.trans_eq (mul_inv_cancel₀ hpos.ne')

/-- At most one scale can contribute more than one k-th of the capacity. -/
theorem scales_sum (k : ℕ) (hk : 0 < k) (p : ℕ → ℕ)
    (hp : ∀ i j, i < j → (k : ℝ)^2 * 2^(p i) * (9/10 : ℝ)^(p j) ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) (z : Fin k → ℝ)
    (hsize : ∀ i, z i ≤ 2^(p i)) (hlin : ∀ i, z i ≤ t)
    (hquad : ∀ i, z i ≤ (9/10 : ℝ)^(p i) * t^2) : ∑ i, z i ≤ 2*t := by
  classical
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have unitSum : (∑ _i : Fin k, t/k) = t := by simp [hk'.ne', mul_div_cancel₀, field]
  have ordered (i j : Fin k) (hij : i < j) (hi : t/k < z i) (hj : t/k < z j) : False := by
    have ht' : 0 < t := (div_nonneg ht hk'.le).trans_lt (hi.trans_le (hlin i))
    have h₁ := (div_lt_iff₀ hk').mp (hi.trans_le (hsize i))
    have h₂ := (div_lt_iff₀ hk').mp (hj.trans_le (hquad j))
    have h₃ : 1 < (9/10 : ℝ)^(p j) * k * t := by
      apply (mul_lt_mul_iff_left₀ ht').mp
      nlinarith only [h₂]
    have h₄ := mul_lt_mul_of_pos_left h₁ (show 0 < (9/10 : ℝ)^(p j) * k by positivity)
    nlinarith only [h₃, h₄, hp i j hij]
  by_cases big : ∃ i, t/k < z i
  · obtain ⟨i, hi⟩ := big
    have other (j : Fin k) (hji : j ≠ i) : z j ≤ t/k := by
      by_contra! hj
      rcases lt_or_gt_of_ne hji with h | h
      · exact ordered j i h hj hi
      · exact ordered i j h hi hj
    calc
      _ ≤ ∑ j : Fin k, ((if i = j then t else 0) + t/k) := sum_le_sum fun j _ => by
        split_ifs with h
        · exact (hlin j).trans (le_add_of_nonneg_right (div_nonneg ht hk'.le))
        · simpa using other j (Ne.symm h)
      _ = 2*t := by rw [sum_add_distrib, unitSum]; simp; ring
  · have h := sum_le_sum (s := (univ : Finset (Fin k))) (f := z) (g := fun _ => t/k)
        (fun i _ => le_of_not_gt (fun hi => big ⟨i, hi⟩))
    linarith [unitSum]

end HallRatioConjecture.Construction
