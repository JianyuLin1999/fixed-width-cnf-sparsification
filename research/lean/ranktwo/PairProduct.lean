import PairDiagonal
import PairAverage
import ProfileBlocks

/-!
# A probability bound from any feasible bipartite flow
-/
namespace Flagship.Containers.Routing.Pair
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {I J : Type*} {L : Finset I} {R : Finset J}
variable {a : I → ℝ} {b c : J → ℝ} {u : I → J → ℝ} {p : I → J → Prop} {t : ℝ}

open Profile

def avoids (p : I → J → Prop) (X : Finset I) (Y : Finset J) : Prop :=
  ∀ i ∈ X, ∀ j ∈ Y, ¬p i j

theorem second_side [DecidableEq J] (R : Finset J) (p : I → J → Prop)
    (b : J → ℝ) (t : ℝ) (X : Finset I) :
    mean R b t (fun Y => if avoids p X Y then 1 else 0) =
      tilt R p b (fun _ => t) X := by
  let S := R.filter (touch p X)
  have hs : S ⊆ R := filter_subset _ _
  have law (Y : Finset J) (hy : Y ⊆ R) : avoids p X Y ↔ Disjoint S Y := by
    rw [disjoint_left]
    constructor
    · intro h j hj hyj
      obtain ⟨_,i,hi,hp⟩ := mem_filter.mp hj
      exact h i hi j hyj hp
    · intro h i hi j hj hp
      exact h (mem_filter.mpr ⟨hy hj,i,hi,hp⟩) hj
  refine Eq.trans (b := mean R b t (fun Y => if Disjoint S Y then 1 else 0))
    (same (fun Y hy => by simp only [law Y hy]) b t) ?_
  rw [missing hs]
  unfold tilt
  congr 2
  unfold S
  rw [sum_filter,mul_sum]
  exact sum_congr rfl fun j _ => by by_cases h : touch p X j <;> simp [h,mul_comm]

theorem product_bound [DecidableEq I] [DecidableEq J] (ht : 0 < t)
    (ha : ∀ i ∈ L, 0 < a i) (hb : ∀ j ∈ R, 0 < b j) {f : I → J → ℝ}
    (hf : Capacity.Feasible L R a b (fun i j => if p i j then a i * b j else 0) f) :
    mean L a t (fun X => mean R b t (fun Y => if avoids p X Y then 1 else 0)) ≤
      Real.exp (-(rateCurve 2 t * Capacity.value L R f)) := by
  simp only [second_side]
  have h₀ (i : I) (_ : i ∈ L) (j : J) (_ : j ∈ R) : 0 ≤ f i j := hf.1.1 i j
  have hu := charges_of_flow (p:=p) hb ht h₀ (fun i _ j _ => hf.1.2 i j) hf.2.1
  refine (average ht ha (fun j hj => (hb j hj).le) (c:=fun _ => t) (fun _ _ => ht.le) hu).trans ?_
  exact Real.exp_le_exp.mpr (neg_le_neg (diagonal_sum ht hb h₀ hf.2.2))

end
end Flagship.Containers.Routing.Pair
