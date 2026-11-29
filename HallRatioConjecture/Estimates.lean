module

public import HallRatioConjecture.Pentagon
import Mathlib.Tactic

@[expose] public section

namespace HallRatioConjecture.Construction
open Finset

private theorem square_bound {a b c d e t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hab : a+b ≤ t) (hbc : b+c ≤ t) (hcd : c+d ≤ t) (hde : d+e ≤ t) (hea : e+a ≤ t) :
    a^2 + b^2 + c^2 + d^2 + e^2 ≤ 9/4 * t^2 := by
  have ht : 0 ≤ t := by linarith
  have small (x : ℝ) (hx : 0 ≤ x) (h : x ≤ 2*t/3) : x^2 ≤ (2*t/3)^2 :=
    (sq_le_sq₀ hx (by positivity)).mpr h
  have peak (x y z u v : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
      (hu : 0 ≤ u) (hv : 0 ≤ v) (hxy : x+y ≤ t) (hzu : z+u ≤ t) (hvx : v+x ≤ t)
      (h : 2*t/3 ≤ x) : x^2+y^2+z^2+u^2+v^2 ≤ 9/4*t^2 := by
    have x' := (sq_le_sq₀ hx ht).mpr (show x ≤ t by linarith)
    have y' := (sq_le_sq₀ hy (show 0 ≤ t/3 by positivity)).mpr (show y ≤ t/3 by linarith)
    have v' := (sq_le_sq₀ hv (show 0 ≤ t/3 by positivity)).mpr (show v ≤ t/3 by linarith)
    have zu := (sq_le_sq₀ (add_nonneg hz hu) ht).mpr hzu
    nlinarith [mul_nonneg hz hu, sq_nonneg t]
  by_cases h₀ : 2*t/3 ≤ a
  · exact peak a b c d e ha hb hc hd he hab hcd hea h₀
  by_cases h₁ : 2*t/3 ≤ b
  · linarith [peak b c d e a hb hc hd he ha hbc hde hab h₁]
  by_cases h₂ : 2*t/3 ≤ c
  · linarith [peak c d e a b hc hd he ha hb hcd hea hbc h₂]
  by_cases h₃ : 2*t/3 ≤ d
  · linarith [peak d e a b c hd he ha hb hc hde hab hcd h₃]
  by_cases h₄ : 2*t/3 ≤ e
  · linarith [peak e a b c d he ha hb hc hd hea hbc hde h₄]
  nlinarith [small a ha (le_of_not_ge h₀), small b hb (le_of_not_ge h₁),
    small c hc (le_of_not_ge h₂), small d hd (le_of_not_ge h₃), small e he (le_of_not_ge h₄),
    sq_nonneg t]

private theorem five_bounds (x : Fin 5 → ℝ) (t : ℝ) (h : ∀ i, 0 ≤ x i)
    (hc : ∀ i, x i + x (i+1) ≤ t) :
    (∑ i, x i) ≤ 5/2*t ∧ (∑ i, (x i)^2) ≤ 9/4*t^2 := by
  have edges : x 0+x 1≤t ∧ x 1+x 2≤t ∧ x 2+x 3≤t ∧ x 3+x 4≤t ∧ x 4+x 0≤t :=
    ⟨hc 0, hc 1, hc 2, hc 3, hc 4⟩
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := edges
  have sq := square_bound (h 0) (h 1) (h 2) (h 3) (h 4) h₀ h₁ h₂ h₃ h₄
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change x 0 + (x 1 + (x 2 + (x 3 + x 4))) ≤ _ ∧
    x 0^2 + (x 1^2 + (x 2^2 + (x 3^2 + x 4^2))) ≤ _
  constructor <;> linarith

/-- Uniform cardinality bounds at two scales for lexicographic powers of the pentagon. -/
theorem estimates (n : ℕ) (s : Finset (Word n)) :
    (s.card : ℝ) ≤ (5/2 : ℝ)^n * capacity (pent n) s ∧
    (s.card : ℝ) ≤ (9/4 : ℝ)^n * (capacity (pent n) s : ℝ)^2 := by
  classical
  induction n with
  | zero =>
    have hu : s.card ≤ 1 := s.card_le_univ.trans_eq (word_card 0)
    have hl := le_capacity (pent 0) (s := s) (t := s) (fun _ h => h)
      (by intro x _ y _ hxy; exact (hxy (Subsingleton.elim (α := Unit) x y)).elim)
    norm_num
    constructor
    · exact_mod_cast hl
    · have hsq : s.card ≤ (capacity (pent 0) s)^2 := by nlinarith [Nat.le_mul_self (capacity (pent 0) s)]
      exact_mod_cast hsq
  | succ n ih =>
    change Finset (Fin 5 × Word n) at s
    let x (i : Fin 5) : ℝ := capacity (pent n) (slice s i)
    let t : ℝ := capacity (step (pent n)) s
    obtain ⟨hlin, hquad⟩ := five_bounds x t (by intro i; dsimp [x]; positivity) (fun i => by
      dsimp only [x, t]
      exact_mod_cast pair_capacity (pent n) s i)
    have total : (s.card : ℝ) = ∑ i, ((slice s i).card : ℝ) := by
      exact_mod_cast slice_card (V := Word n) s
    change (s.card : ℝ) ≤ (5/2 : ℝ)^(n+1) * t ∧ (s.card : ℝ) ≤ (9/4 : ℝ)^(n+1) * t^2
    rw [total]
    constructor
    · calc
        _ ≤ ∑ i, (5/2 : ℝ)^n * x i := sum_le_sum fun i _ => (ih (slice s i)).1
        _ ≤ _ := by rw [← mul_sum, pow_succ]; exact (mul_le_mul_of_nonneg_left hlin (by positivity)).trans_eq (by ring)
    · calc
        _ ≤ ∑ i, (9/4 : ℝ)^n * (x i)^2 := sum_le_sum fun i _ => (ih (slice s i)).2
        _ ≤ _ := by rw [← mul_sum, pow_succ]; exact (mul_le_mul_of_nonneg_left hquad (by positivity)).trans_eq (by ring)

end HallRatioConjecture.Construction
