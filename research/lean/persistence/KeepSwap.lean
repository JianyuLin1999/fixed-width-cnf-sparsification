import KeepCut

/-!
# A marked change of variables for arbitrary vertex activities
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h : V → ℝ} {b : Finset V → ℝ} {f : V → V}

def volume (W : Finset V) (z : V → ℝ) (g : Finset V → ℝ) :=
  ∑ Y ∈ W.powerset, product z Y * g Y

theorem move (hb : Based H W) (z : V → ℝ) (F : Finset V) (g : Finset V → ℝ) :
    (∑ X ∈ W.powerset, if opens H X F then product z X * (product z F * g (X ∪ F)) else 0)
     = ∑ Z ∈ W.powerset, if pointed H Z F then product z Z * g Z else 0 := by
  rw [← sum_filter,← sum_filter]
  apply sum_bij' (fun X _ => X ∪ F) (fun Z _ => Z \ F)
  · intro X h
    obtain ⟨hx,h₁,h₂⟩ := mem_filter.mp h
    obtain ⟨_,hn,hf⟩ := enter h₁ h₂
    obtain ⟨E,he,rfl⟩ := (lives h₂).1
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset (mem_powerset.mp hx)
      (sdiff_subset.trans (hb E he).2)),hn,hf⟩
  · intro Z h
    obtain ⟨hz,hn,hs⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans (mem_powerset.mp hz)),
      (leave hn hs).2⟩
  · intro X h
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp h
    exact union_sdiff_cancel_right (enter h₁ h₂).1
  · intro Z h
    obtain ⟨_,hn,hs⟩ := mem_filter.mp h
    exact sdiff_union_of_subset (leave hn hs).1
  · intro X h
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp h
    rw [product,product,product,prod_union (enter h₁ h₂).1,mul_assoc]

theorem exchange (hb : Based H W) (z : V → ℝ) (g : Finset V → Finset V → ℝ) :
    volume W z (fun Y => okay H Y * ∑ F ∈ live H Y, product z F * g (Y ∪ F) F)
    = volume W z (fun Z => ∑ F ∈ (core H Z).powerset.erase ∅, g Z F) := by
  unfold volume
  refine Eq.trans (sum_congr rfl fun Y _ =>
    (opens_row hb (product z Y) (fun F => product z F * g (Y ∪ F) F) Y).symm) ?_
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl fun F _ => move hb z F (fun Z => g Z F)) ?_
  rw [sum_comm]
  exact sum_congr rfl fun Z hZ => pointed_row (mem_powerset.mp hZ) _ (g Z)

end
end Flagship.Containers.Routing.Persistence
