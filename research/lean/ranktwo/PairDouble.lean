import PairSwitch
import ProfileDifferential

/-!
# Swapping two independent samples into a compatible pair
-/
namespace Flagship.Containers.Routing.Pair
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H : Graph V} {L R A B W : Finset V}
variable {w : V → ℝ} {t T : ℝ}

open Profile

def related (H : Graph V) (i j : V) : Prop := ({i,j} : Finset V) ∈ H

theorem compatible (h : Legal H A) (h' : Legal H B) :
    avoids (related H) (switch H (A,B)).1 (switch H (A,B)).2 := by
  let U := A ∪ B
  let S := side H U
  have hs : Legal H S ∧ Legal H (U \ S) := by
    have h0 : ∃ S, Legal H S ∧ Legal H (U \ S) := by
      refine ⟨A,h,h'.mono ?_⟩
      intro i hi
      exact (mem_union.mp (mem_sdiff.mp hi).1).resolve_left (mem_sdiff.mp hi).2
    unfold S side
    rw [dif_pos h0]
    exact h0.choose_spec
  have hh {Z : Finset V} {i j : V} (hz : Legal H Z) (hi : i ∈ Z) (hj : j ∈ Z) :
      ¬related H i j :=
    fun he => hz {i,j} he (insert_subset hi (singleton_subset_iff.mpr hj))
  intro i hi j hj
  change i ∈ (A ∩ S) ∪ (B \ S) at hi
  change j ∈ (B ∩ S) ∪ (A \ S) at hj
  rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
  · exact hh hs.1 (mem_inter.mp hi).2 (mem_inter.mp hj).2
  · exact hh h (mem_inter.mp hi).1 (mem_sdiff.mp hj).1
  · exact hh h' (mem_sdiff.mp hi).1 (mem_inter.mp hj).1
  · exact hh hs.2
      (mem_sdiff.mpr ⟨mem_union_right _ (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩)
      (mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mp hj).1,(mem_sdiff.mp hj).2⟩)

def compatibleWeight (p : V → V → Prop) (w : V → ℝ) (t : ℝ) (z : Finset V × Finset V) :=
  Profile.line w t z.1 * Profile.line w t z.2 * if avoids p z.1 z.2 then 1 else 0

theorem pair_sum (H : Graph V) (W : Finset V) (hw : ∀ i, 0 < w i) (ht : 0 ≤ t) :
    (∑ X ∈ W.powerset, Profile.line w t X * okay H X)^2 ≤
      ∑ z ∈ W.powerset ×ˢ W.powerset, compatibleWeight (related H) w t z := by
  let g := compatibleWeight (related H) w t
  have he : (∑ z ∈ W.powerset ×ˢ W.powerset, g (switch H z)) =
      ∑ z ∈ W.powerset ×ˢ W.powerset, g z := by
    apply sum_bij' (fun z _ => switch H z) (fun z _ => switch H z)
    · exact fun _ h => stable h H
    · exact fun _ h => stable h H
    · exact fun z _ => involution H z
    · exact fun z _ => involution H z
    · exact fun _ _ => rfl
  refine le_trans ?_ he.le
  rw [sum_product,sq,sum_mul]
  apply sum_le_sum
  intro X hx
  rw [mul_sum]
  apply sum_le_sum
  intro Y hy
  unfold g compatibleWeight
  rw [preserve]
  have hl := line_nn ht (fun v _ => (hw v).le) (mem_powerset.mp hx)
  have hr := line_nn ht (fun v _ => (hw v).le) (mem_powerset.mp hy)
  by_cases h : Legal H X
  · by_cases h' : Legal H Y
    · simp [okay,h,h',compatible h h']
    simp only [okay,if_neg h',mul_zero]
    split_ifs <;> positivity
  simp only [okay,if_neg h,mul_zero,zero_mul]
  split_ifs <;> positivity

end
end Flagship.Containers.Routing.Pair
