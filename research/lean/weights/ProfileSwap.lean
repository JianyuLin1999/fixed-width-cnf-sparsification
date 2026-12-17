import ProfileRate

/-!
# Transporting an arbitrary function of the difference
-/
namespace Flagship.Containers.Routing.Profile
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}

open Pivotal

theorem exchange (hb : Based H W) (w : V → ℝ) (t : ℝ) (F : Finset V) (x : ℝ) :
    (∑ X ∈ W.powerset, if opens H X F then line w t X * (line w t F * x) else 0)
     = ∑ Z ∈ W.powerset, if pointed H Z F then line w t Z * x else 0 := by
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
    simp only [line,prod_union (enter h₁ h₂).1,mul_assoc]

theorem move (hb : Based H W) (w : V → ℝ) (t : ℝ) (f : Finset V → ℝ) :
    mean W w t (fun X => okay H X * ∑ F ∈ live H X, line w t F*f F)
      = mean W w t (fun Z => ∑ F ∈ (core H Z).powerset.erase ∅, f F) := by
  unfold mean
  congr 1
  refine Eq.trans (sum_congr rfl fun X _ =>
    (opens_row hb (line w t X) (fun F => line w t F*f F) X).symm) ?_
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl fun F _ => exchange hb w t F (f F)) ?_
  rw [sum_comm]
  exact sum_congr rfl fun Z hZ => pointed_row (mem_powerset.mp hZ) _ f

end
end Flagship.Containers.Routing.Profile
