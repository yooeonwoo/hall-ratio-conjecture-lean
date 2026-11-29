module

public import HallRatioConjecture.Bounds
import Mathlib.Tactic

@[expose] public section

namespace HallRatioConjecture.Construction
open Finset SimpleGraph

variable {I : Type} {V : I → Type} (H : ∀ i, SimpleGraph (V i))

/-- All vertices from distinct summands are adjacent. -/
def joinGraph : SimpleGraph (Sigma V) where
  Adj a b := ∀ e : a.1 = b.1, (H b.1).Adj (e ▸ a.2) b.2
  symm := ⟨by
    rintro ⟨i,x⟩ ⟨j,y⟩ h e
    change j = i at e
    subst j
    exact (h rfl).symm⟩
  loopless := ⟨fun x h => (H x.1).loopless.irrefl x.2 (h rfl)⟩

variable [Fintype I] [DecidableEq I] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

def component (s : Finset (Sigma V)) (i : I) := univ.filter fun v => Sigma.mk i v ∈ s

def embed (i : I) : V i ↪ Sigma V := ⟨Sigma.mk i, sigma_mk_injective⟩

theorem component_sum (s : Finset (Sigma V)) :
    s.card = ∑ i, (component s i).card := by
  classical
  simpa [component, sum_boole] using
    (Fintype.sum_sigma (f := fun x : Sigma V => if x ∈ s then (1 : ℕ) else 0))

theorem component_capacity (s : Finset (Sigma V)) (i : I) :
    capacity (H i) (component s i) ≤ capacity (joinGraph H) s := by
  classical
  obtain ⟨t, hsub, ht, eq⟩ := capacity_attained (H i) (component s i)
  have sub : t.map (embed i) ⊆ s := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp (hsub hv)).2
  have ind : (joinGraph H).IsIndepSet (t.map (embed i) : Finset _) := by
    intro x hx y hy hxy ha
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hy
    exact ht hv hw (fun e => hxy (congrArg (embed i) e)) (ha rfl)
  simpa [eq] using le_capacity (joinGraph H) sub ind

theorem join_lower (d : I → ℝ) (hpos : ∀ i, 0 ≤ d i)
    (hi : ∀ i (s : Finset (V i)), (H i).IsIndepSet s → (s.card : ℝ) * d i ≤ 1) :
    (∑ i, (Fintype.card (V i) : ℝ) * d i) ≤ (joinGraph H).fractionalChromaticNumber := by
  classical
  have bound := dual_bound (joinGraph H) (fun v => d v.1) (fun v => hpos v.1) (by
    intro s hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨⟨i,v⟩, hv⟩
    · simp
    have same (x : Sigma V) (hx : x ∈ s) : x.1 = i := by
      by_contra hn
      exact hs hx hv (fun e => hn (congrArg Sigma.fst e)) (fun e => (hn e).elim)
    have eq : s = (component s i).map (embed i) := by
      ext ⟨j,w⟩
      constructor
      · intro hw
        have hij : j = i := same ⟨j,w⟩ hw
        subst j
        exact mem_map.mpr ⟨w, by simpa [component] using hw, rfl⟩
      · intro hw
        obtain ⟨a,ha,e⟩ := mem_map.mp hw
        exact e ▸ (show embed i a ∈ s from (mem_filter.mp ha).2)
    have ind : (H i).IsIndepSet (component s i) := by
      intro x hx y hy hxy ha
      exact hs (mem_filter.mp hx).2 (mem_filter.mp hy).2 (fun e => hxy (sigma_mk_injective e))
        (fun _ => ha)
    rw [eq, sum_map]
    simpa [embed] using hi i (component s i) ind)
  simpa [Fintype.sum_sigma] using bound

end HallRatioConjecture.Construction
