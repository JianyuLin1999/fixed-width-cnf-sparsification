import RoundSwitch
import RoundTraceback

/-!
# A reversible change of sample for a fixed missing set
-/
namespace Flagship.Containers.Routing.Rounding
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {q p : V → ℝ} {b : Finset V → ℝ} {f : V → V}

def back (A : Graph V) (b : Finset V → ℝ) (W Y : Finset V) :=
  W.powerset.filter fun T => T ⊆ Y ∧ minimal A b (Y \ T) T

theorem demand_forward (hx : X ⊆ W) (ht : T ∈ demands A b W X) :
    X ∪ T ⊆ W ∧ T ∈ back A b W (X ∪ T) := by
  obtain ⟨hs,hd,hm⟩ := keeper ht
  refine ⟨union_subset hx hs,mem_filter.mpr
    ⟨mem_powerset.mpr hs,subset_union_right,?_⟩⟩
  rwa [union_sdiff_cancel_right hd]

theorem demand_back (hy : Y ⊆ W) (ht : T ∈ back A b W Y) :
    Y \ T ⊆ W ∧ T ∈ demands A b W (Y \ T) := by
  obtain ⟨h,_,hm⟩ := mem_filter.mp ht
  refine ⟨sdiff_subset.trans hy,mem_filter.mpr ⟨mem_powerset.mpr ?_,hm⟩⟩
  intro v hv
  exact mem_sdiff.mpr ⟨mem_powerset.mp h hv,fun h' => (mem_sdiff.mp h').2 hv⟩

theorem transport (hk : 0 < k) (hq : ∀ v, 0 ≤ q v) (A : Graph V)
    (b : Finset V → ℝ) (W T : Finset V) (d : ℝ) :
    ∑ X ∈ W.powerset with T ∈ demands A b W X, weight (draw q k) W X * (product q T * d) =
    ∑ Y ∈ W.powerset with T ∈ back A b W Y, weight (draw q k) W Y * ((k:ℝ)^T.card * d) := by
  apply sum_bij' (fun X _ => X ∪ T) (fun Y _ => Y \ T)
  · intro X h
    obtain ⟨hx,ht⟩ := mem_filter.mp h
    obtain ⟨hs,hd⟩ := demand_forward (mem_powerset.mp hx) ht
    exact mem_filter.mpr ⟨mem_powerset.mpr hs,hd⟩
  · intro Y h
    obtain ⟨hy,ht⟩ := mem_filter.mp h
    obtain ⟨hs,hd⟩ := demand_back (mem_powerset.mp hy) ht
    exact mem_filter.mpr ⟨mem_powerset.mpr hs,hd⟩
  · intro X h
    exact union_sdiff_cancel_right (keeper (mem_filter.mp h).2).2.1
  · intro Y h
    exact sdiff_union_of_subset (mem_filter.mp (mem_filter.mp h).2).2.1
  intro X h
  obtain ⟨ht,hd,_⟩ := keeper (mem_filter.mp h).2
  rw [←mul_assoc,←mul_assoc,switch hk hq ht hd]

end
end Flagship.Containers.Routing.Rounding
