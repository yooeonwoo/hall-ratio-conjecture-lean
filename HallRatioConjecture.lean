module

public import HallRatioConjecture.Estimates
public import HallRatioConjecture.Join
public import HallRatioConjecture.Scales
import Mathlib.Tactic

@[expose] public section

open SimpleGraph Finset

namespace HallRatioConjecture
open Construction

/-- Each scale contributes the same amount to the dual colouring bound. Its copies
contribute significantly to the Hall ratio only in a scale-specific capacity range. -/
private theorem layered (k : ℕ) (hk : 0 < k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (K : ℝ),
      0 < K ∧ hallRatio G ≤ 2*K ∧ (k : ℝ)*K ≤ G.fractionalChromaticNumber := by
  classical
  obtain ⟨p, mono, sep⟩ := separated k hk
  let K : ℝ := 5 ^ p k
  have hK : 0 < K := by dsimp [K]; positivity
  let m (i : Fin k) := 5^(p k - p i) * 2^(p i)
  have count (i : Fin k) : (m i : ℝ) * (5 : ℝ)^(p i) = K * 2^(p i) := by
    have poweq : (5 : ℝ)^(p k-p i) * 5^(p i) = K := by
      rw [← pow_add, Nat.sub_add_cancel (mono i.isLt.le)]
    dsimp [m]
    push_cast
    linear_combination 2^(p i) * poweq
  have normalized (i : Fin k) : (m i : ℝ) * (5/2 : ℝ)^(p i) = K := by
    rw [div_pow, ← mul_div_assoc, div_eq_iff (by positivity)]
    exact count i
  have quadratic (i : Fin k) : (m i : ℝ) * (9/4 : ℝ)^(p i) = K * (9/10 : ℝ)^(p i) := by
    rw [← normalized i, mul_assoc, ← mul_pow]
    norm_num
  let Idx := (i : Fin k) × Fin (m i)
  let W (a : Idx) := Word (p a.1)
  let H (a : Idx) : SimpleGraph (W a) := pent (p a.1)
  let G := joinGraph H
  refine ⟨Sigma W, inferInstance, inferInstance, G, K, hK, ?_, ?_⟩
  · apply hallRatio_upper G (by positivity)
    intro s
    let t : ℝ := capacity G s
    have ht : 0 ≤ t := by dsimp [t]; positivity
    let a (i : Fin k) (j : Fin (m i)) : ℝ := (component s (⟨i,j⟩ : Idx)).card
    let z (i : Fin k) : ℝ := (∑ j, a i j) / K
    have total : (s.card : ℝ) / K = ∑ i, z i := by
      have h : (s.card : ℝ) = ∑ u : Idx, ((component s u).card : ℝ) := by
        exact_mod_cast component_sum s
      rw [h, Fintype.sum_sigma, sum_div]
    have aggregate (i : Fin k) (b u : ℝ) (h : ∀ j, a i j ≤ b) (hu : (m i : ℝ)*b ≤ u*K) :
        z i ≤ u := by
      apply (div_le_iff₀ hK).mpr
      exact (sum_le_sum (s := univ) (fun j _ => h j)).trans (by simpa using hu)
    have bound (i : Fin k) (j : Fin (m i)) :
        (capacity (pent (p i)) (component s (⟨i,j⟩ : Idx)) : ℝ) ≤ t := by
      dsimp only [t]
      exact_mod_cast component_capacity H s (⟨i,j⟩ : Idx)
    have hlin (i : Fin k) (j : Fin (m i)) := (estimates (p i) (component s (⟨i,j⟩ : Idx))).1
    have hquad (i : Fin k) (j : Fin (m i)) := (estimates (p i) (component s (⟨i,j⟩ : Idx))).2
    have sumBound := scales_sum k hk p sep t ht z (fun i => by
      apply aggregate i (5^(p i))
      · intro j
        dsimp only [a]
        exact_mod_cast ((component s (⟨i,j⟩ : Idx)).card_le_univ.trans_eq (word_card (p i)))
      · rw [count, mul_comm]) (fun i => by
      apply aggregate i ((5/2 : ℝ)^(p i)*t)
      · intro j
        exact (hlin i j).trans (mul_le_mul_of_nonneg_left (bound i j) (by positivity))
      · rw [← mul_assoc, normalized, mul_comm]) (fun i => by
      apply aggregate i ((9/4 : ℝ)^(p i)*t^2)
      · intro j
        have h : (capacity (pent (p i)) (component s (⟨i,j⟩ : Idx)) : ℝ) ≤ t := by
          exact bound i j
        exact (hquad i j).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) h 2) (by positivity))
      · rw [← mul_assoc, quadratic]; exact le_of_eq (by ring))
    rw [← total] at sumBound
    exact ((div_le_iff₀ hK).mp sumBound).trans_eq (by dsimp [t]; ring)
  · let d (u : Idx) : ℝ := (2 ^ p u.1 : ℝ)⁻¹
    have lower := join_lower H d (fun u => by dsimp [d]; positivity) (by
      intro u s hs
      have h : (s.card : ℝ) ≤ 2^p u.1 := by exact_mod_cast indep_card (p u.1) s hs
      simpa [d, ← div_eq_mul_inv, div_le_one (by positivity : (0 : ℝ) < 2^(p u.1))] using h)
    have eq : (∑ u : Idx, (Fintype.card (W u) : ℝ) * d u) = k*K := by
      rw [Fintype.sum_sigma]
      change (∑ i : Fin k, ∑ _j : Fin (m i), (Fintype.card (Word (p i)) : ℝ) * (2^p i : ℝ)⁻¹) = _
      simp only [word_card, Nat.cast_pow, Nat.cast_ofNat, ← div_eq_mul_inv, ← div_pow,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, normalized]
    exact eq ▸ lower

theorem hall_ratio_conjecture.variants.unbounded (C : ℝ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      C * hallRatio G < G.fractionalChromaticNumber := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * max C 1)
  have hmax : (0 : ℝ) < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨V, f, d, G, K, hK, hh, hc⟩ := layered k (by exact_mod_cast (show (0 : ℝ) < k by linarith))
  refine ⟨V, f, d, G, ?_⟩
  have hρ : 0 ≤ hallRatio G := Real.sSup_nonneg (by rintro _ ⟨s, _, rfl⟩; positivity)
  calc
    C * hallRatio G ≤ max C 1 * hallRatio G := mul_le_mul_of_nonneg_right (le_max_left _ _) hρ
    _ ≤ max C 1 * (2*K) := mul_le_mul_of_nonneg_left hh hmax.le
    _ < (k : ℝ)*K := by linarith [mul_lt_mul_of_pos_right hk hK]
    _ ≤ _ := hc

theorem hall_ratio_conjecture : ¬
    ∃ C : ℝ, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.fractionalChromaticNumber ≤ C * hallRatio G := by
  rintro ⟨C,h⟩
  obtain ⟨V, f, d, G, hG⟩ := hall_ratio_conjecture.variants.unbounded C
  exact (h G).not_gt hG

end HallRatioConjecture
