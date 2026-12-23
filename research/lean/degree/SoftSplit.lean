import SoftEnergy

/-!
# Separating single and multiple insertions
-/
namespace Flagship.Containers.Routing.Soft
open Finset Function Fragments Shadow
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A B G : Graph V}
variable {W X Y Z E F S T P R : Finset V} {v : V} {f g : Finset V → ℝ}
variable {a b t x q u c y δ : ℝ} {k n m d : ℕ}

def inc (x : ℝ) (X S E : Finset V) :=
  toll x E * bit (E ⊆ S ∪ X) - toll x E * bit (E ⊆ X)

def piece (x : ℝ) (X F E : Finset V) :=
  if 2 ≤ F.card ∧ E \ X = F then toll x E else 0

theorem piece_nn (hx : 0 ≤ x) (X F E : Finset V) : 0 ≤ piece x X F E := by
  rw [piece]
  split
  · exact toll_nn hx E
  · exact le_rfl

theorem inc_nn (hx : 0 ≤ x) (X S E : Finset V) : 0 ≤ inc x X S E := by
  by_cases h : E ⊆ X
  · simp [inc,bit,h,h.trans (subset_union_right (s₁:=S))]
  · rw [inc,bit,bit,if_neg h,mul_zero,sub_zero]
    exact mul_nonneg (toll_nn hx _) (by split <;> norm_num)

theorem parts (hx : 0 ≤ x) (X S E : Finset V) :
    inc x X S E ≤ (∑ v ∈ S, inc x X {v} E) +
      ∑ F ∈ S.powerset, piece x X F E := by
  have h₁ : 0 ≤ ∑ v ∈ S, inc x X {v} E := sum_nonneg fun _ _ => inc_nn hx ..
  have h₂ : 0 ≤ ∑ F ∈ S.powerset, piece x X F E :=
    sum_nonneg fun _ _ => piece_nn hx ..
  by_cases he : E ⊆ S ∪ X
  · by_cases hs : E ⊆ X
    · simpa [inc,bit,he,hs] using add_nonneg h₁ h₂
    have h : E \ X ⊆ S := by
      intro v hv
      obtain ⟨h₃,h₄⟩ := mem_sdiff.mp hv
      exact (mem_union.mp (he h₃)).resolve_right h₄
    rw [inc,bit,bit,if_pos he,if_neg hs,mul_one,mul_zero,sub_zero]
    by_cases hn : 2 ≤ (E \ X).card
    · refine le_add_of_nonneg_of_le h₁ ?_
      have hh := single_le_sum (f:=fun F => piece x X F E)
        (fun _ _ => piece_nn hx _ _ _) (mem_powerset.mpr h)
      simpa [piece,hn] using hh
    · have ho : (E \ X).card = 1 := by
        have := card_pos.mpr (sdiff_nonempty.mpr hs)
        omega
      obtain ⟨v,hv⟩ := card_eq_one.mp ho
      rw [hv,singleton_subset_iff] at h
      have h' : E ⊆ {v} ∪ X := by
        intro y hy
        by_cases hh : y ∈ X
        · exact mem_union_right _ hh
        · exact mem_union_left _ (hv.le (mem_sdiff.mpr ⟨hy,hh⟩))
      refine le_add_of_le_of_nonneg ?_ h₂
      have hh := single_le_sum (f:=fun w => inc x X {w} E)
        (fun _ _ => inc_nn hx _ _ _) h
      simpa only [inc,bit,if_pos h',if_neg hs,mul_one,mul_zero,sub_zero] using hh
  · have h : ¬E ⊆ X := fun he' => he (he'.trans subset_union_right)
    simpa [inc,bit,he,h] using add_nonneg h₁ h₂

end
end Flagship.Containers.Routing.Soft
