import FlexPrices

/-!
# Tests can always avoid the fingerprint
-/
namespace Flagship.Containers.Routing.WeightedCells
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {ι : Type v}
variable {H : Graph V} {S C T W I J U A B F X : Finset V} {v : V}
variable {w d β a b : V → ℝ} {t x y z : ℝ} {r : ℕ}

theorem hereditary (hw : ∀ i, 0 ≤ w i) (ht : Erasure.scale r ≤ t) (h₁ : 1 ≤ r) (hs : Legal H T) (hr : ∀ E ∈ H, E.card ≤ r)
    (h : ∀ B ⊆ C \ T, base w β t B ≤ log (part w t H T B)) :
    Local H w β (Erasure.coefficient (5/12) r t) T C := by
  intro A ha
  obtain ⟨G,hg,hu⟩ := residual_cost hw ht h₁ hs hr
    (h (A \ T) (sdiff_subset_sdiff ha Subset.rfl))
  have hl := lift_cover hg
  have hb : Based G (A \ T) := on_cover
    (ranked.base (r:=r) (residual_ok hs hr)) hg
  let J := G.filter fun F => ∃ E ∈ induced H A, F ⊆ E
  refine ⟨J,⟨?_,?_⟩,fun F hf => hb F (mem_filter.mp hf).1,le_trans ?_ hu⟩
  · intro E he
    obtain ⟨hm,hA⟩ := mem_filter.mp he
    have ht : E ⊆ T ∪ (A \ T) := cut.mp (sdiff_subset_sdiff hA Subset.rfl)
    obtain ⟨F,hf,hF⟩ := hl.1 _ (mem_filter.mpr ⟨hm,ht⟩)
    exact ⟨F,mem_filter.mpr ⟨hf,E,he,hF⟩,hF⟩
  · intro F hf
    obtain ⟨hm,hF⟩ := mem_filter.mp hf
    exact ⟨(hb F hm).1,hF⟩
  · have hn : 0 ≤ Erasure.coefficient (5/12) r t :=
      le_trans (by norm_num : (0:ℝ) ≤ 1/3) (le_max_left _ _)
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun _ _ _ => prod_nonneg (fun i _ => hw i))) hn

end
end Flagship.Containers.Routing.WeightedCells
