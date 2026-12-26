import SplitSpreadCount
import SplitWidthMinimal

/-!
# The weight needed from minor rows opposite a large row
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T d : ℝ}
variable {k m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j l : I}

theorem Failure.supply (a : Failure W w f T J m) {v₀ : V}
    (hv : v₀ ∈ large W f J) :
    1 - mass w (largeOpp W f J (omissions f J v₀)) ≤
      2 * feed W w f J v₀ := by
  let P := omissions f J v₀
  let Q := J \ P
  let U := minor W f J ∩ pool W f J P
  let B := largeOpp W f J P
  have hp : RowAt f J P := (mem_filter.mp (mem_filter.mp hv).1).2
  have hj : 0 < (J.card:ℝ) := a.labels
  have hq : (J.card:ℝ) ≤ 2*Q.card := by
    unfold Q
    rw [card_sdiff_of_subset hp.sub.1,Nat.cast_sub (card_le_card hp.sub.1)]
    linarith [a.row_half hp]
  have he : pool W f J P = B ∪ U := by
    apply Subset.antisymm _ (union_subset inter_subset_right inter_subset_right)
    intro u hu
    by_cases hv' : u ∈ large W f J
    · exact mem_union_left _ (mem_inter.mpr ⟨hv',hu⟩)
    have hl : u ∈ living W f J :=
      mem_filter.mpr ⟨(mem_core.mp (mem_sdiff.mp hu).1).1,(hp.neighbor hu).1⟩
    exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hl,hv'⟩,hu⟩)
  have hd : Disjoint B U := by
    refine disjoint_left.mpr fun _ hb hu => ?_
    exact (mem_sdiff.mp (mem_inter.mp hu).1).2 (mem_inter.mp hb).1
  have ht := a.fam.count hp (Q:=Q) sdiff_subset
    (disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁)
  rw [he,sum_union hd] at ht
  have hb : (∑ u ∈ B, w u * ((Q ∩ omissions f J u).card:ℝ)) ≤
      mass w B * Q.card := by
    rw [mass,sum_mul]
    exact sum_le_sum fun u _ =>
      mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card inter_subset_left)
        (a.fam.pos u)
  have hu : (∑ u ∈ U, w u * ((Q ∩ omissions f J u).card:ℝ)) ≤
      J.card * feed W w f J v₀ := by
    rw [feed,mul_sum]
    refine sum_le_sum fun u _ => ?_
    rw [freq,mul_left_comm,mul_div_cancel₀ _ hj.ne']
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card inter_subset_right)
      (a.fam.pos u)
  have hf : 0 ≤ feed W w f J v₀ := by
    unfold feed
    refine sum_nonneg fun u _ => mul_nonneg (a.fam.pos u) ?_
    exact div_nonneg (Nat.cast_nonneg _) hj.le
  change 1 - mass w B ≤ _
  apply le_of_mul_le_mul_right _ (by linarith : 0 < (Q.card:ℝ))
  linarith only [ht,hb,hu,mul_le_mul_of_nonneg_right hq hf]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
