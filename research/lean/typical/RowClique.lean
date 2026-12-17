import CliqueRows

/-!
# A uniform row bound for counting graph cliques inside a fixed subset
-/
namespace Typical.Dense
open Finset Extensions Moments Dependent Induced
open scoped Classical
noncomputable section
variable {n j u : ℕ} {X U : Point n}

theorem restricted_mean (U : Point n) (j : ℕ) :
    mean (edges n 2) (U.powersetCard j) = expected U.card 2 j := by
  have h (Y) (hy : Y ∈ U.powersetCard j) :
      mass (edges n 2 Y) = 1/(2:ℝ)^(j.choose 2) := by
    rw [mass,edges_card,(mem_powersetCard.mp hy).2]
  rw [Dependent.mean,sum_congr rfl h,sum_const,nsmul_eq_mul,card_powersetCard,expected]
  ring

theorem row_clique (hs : 0 < U.card) (hx : X.card = j)
    (hz : Z U.card j * slope j ≤ 1) :
    row (edges n 2) (U.powersetCard j) (edges n 2 X) ≤
      ((j:ℝ)+1) * (2 * Z U.card j ^ 2 * ideal U.card 2 0 j) * mass (edges n 2 X) := by
  let A := touches (edges n 2) (U.powersetCard j) (edges n 2 X)
  have hspan (Y) (hy : Y ∈ A) : (Y ∩ X).card ∈ Icc 2 j := by
    have hn : (edges n 2 (Y ∩ X)).Nonempty := by
      rw [Links.edge_inter]
      obtain ⟨e,h₁,h₂⟩ := not_disjoint_iff.mp (mem_filter.mp hy).2
      exact ⟨e,mem_inter.mpr ⟨h₁,h₂⟩⟩
    have he := card_pos.mpr hn
    rw [edges_card] at he
    exact mem_Icc.mpr ⟨le_of_not_gt fun h => (Nat.choose_eq_zero_of_lt h).not_gt he,
      (card_le_card inter_subset_right).trans hx.le⟩
  have hrow (u) (hu : u ∈ Icc 2 j) :
      ∑ Y ∈ A.filter (fun Y => (Y ∩ X).card = u), mass (edges n 2 X ∪ edges n 2 Y) ≤
      2 * Z U.card j ^ 2 * ideal U.card 2 0 j * mass (edges n 2 X) := by
    let F := (U.powersetCard j).filter (fun Y => (Y ∩ X).card = u)
    have hsub : A.filter (fun Y => (Y ∩ X).card = u) ⊆ F :=
      filter_subset_filter _ (filter_subset _ _)
    have he (Y) (hy : Y ∈ F) :
        mass (edges n 2 X ∪ edges n 2 Y) =
        (2^(u.choose 2)/2^(j.choose 2))*mass (edges n 2 X) := by
      obtain ⟨hy',h⟩ := mem_filter.mp hy
      change fee _ = _ * fee _
      rw [fee_union,← Links.edge_inter,edges_card,h,
        show fee (edges n 2 Y) = 1/(2:ℝ)^(j.choose 2) by
          rw [fee,edges_card,(mem_powersetCard.mp hy').2]]
      ring
    apply le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (mass_pos _).le))
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul,← mul_assoc,← mul_div_assoc]
    exact mul_le_mul_of_nonneg_right
      (factor hs hx (mem_Icc.mp hu).1 (mem_Icc.mp hu).2 hz) (mass_pos _).le
  unfold row
  rw [← sum_fiberwise_of_maps_to (g:=fun Y => (Y ∩ X).card) hspan]
  apply (sum_le_sum hrow).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,← mul_assoc]
  have hle : ((↑(j+1-2:ℕ)):ℝ) ≤ j+1 := by exact_mod_cast (show j+1-2 ≤ j+1 by omega)
  have hp := ideal_pos hs 2 0 j
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) (mass_pos _).le

end
end Typical.Dense
