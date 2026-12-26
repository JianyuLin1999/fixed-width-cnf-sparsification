import VarySlope
import VaryDual

/-!
# The selected density is decreasing
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

variable [DecidableEq V]

theorem Chosen.not_rising (ht : Chosen W P p K f) (hi : i ∈ W) (hx : X ⊆ W)
    (hy : insert i X ∈ K) : log (f (insert i X)) - log (f X) ≤ 0 := by
  let J := W.powerset.filter (fun Y => insert i Y ∈ K)
  let D := fun Y => log (f (insert i Y)) - log (f Y)
  have hj : X ∈ J := mem_filter.mpr ⟨mem_powerset.mpr hx,hy⟩
  obtain ⟨Y,hY,hmax⟩ := exists_max_image J D ⟨X,hj⟩
  have hu : ∀ Z ⊆ W, insert i Z ∈ K → log (f (insert i Z)) - log (f Z) ≤ D Y :=
    fun Z hz hh => hmax Z (mem_filter.mpr ⟨mem_powerset.mpr hz,hh⟩)
  refine (hmax X hj).trans ?_
  by_cases h : i ∈ Y
  · simp [D,insert_eq_of_mem h]
  have he : D Y ≤ D Y/4 := ht.drift_slope hi h hu (mem_filter.mp hY).2
  linarith

theorem Chosen.insert_le (ht : Chosen W P p K f) (hi : i ∈ W) (hx : X ⊆ W) :
    f (insert i X) ≤ f X := by
  simpa using ht.slope (c:=0) hi (fun _ hY hy => ht.not_rising hi hY hy) hx

theorem Chosen.union_le (ht : Chosen W P p K f) (hs : S ⊆ W) (hx : X ⊆ W) :
    f (S ∪ X) ≤ f X := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert v S hv ih =>
    obtain ⟨hi,hS⟩ := insert_subset_iff.mp hs
    rw [insert_union]
    exact (ht.insert_le hi (union_subset hS hx)).trans (ih hS)

theorem Chosen.decreasing (ht : Chosen W P p K f) : Decreases W f := by
  refine ⟨ht.prob.nn,fun X Y hxy hy => ?_⟩
  simpa only [union_eq_left.mpr hxy] using ht.union_le hy (hxy.trans hy)

end
end Flagship.Containers.Routing.Erasure
