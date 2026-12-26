import RepairRows

/-!
# Selection of a minimum fault and a positive amount of captured weight
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

theorem choose_pivot (h : ¬ Cheap H W w U (1/100)) :
    ∃ i ∈ U, ∃ j ∈ adj H U i, fault H W w i j < 1/100 ∧ Cheap H W w U (fault H W w i j) := by
  let P := (U ×ˢ U).filter fun z => z.2 ∈ adj H U z.1
  have hm (i j : V) : (i,j) ∈ P ↔ i ∈ U ∧ j ∈ adj H U i := by
    simp only [P,mem_filter,mem_product]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,adj_sub H U i h.2⟩,h.2⟩⟩
  unfold Cheap at h
  push Not at h
  obtain ⟨i,hi,j,hj,hl⟩ := h
  obtain ⟨⟨x,y⟩,hp,hc⟩ := exists_min_image P (fun z => fault H W w z.1 z.2)
    ⟨(i,j),(hm i j).mpr ⟨hi,hj⟩⟩
  obtain ⟨hx,hy⟩ := (hm x y).mp hp
  exact ⟨x,hx,y,hy,(hc (i,j) ((hm _ _).mpr ⟨hi,hj⟩)).trans_lt hl,
    fun i hi j hj => hc (i,j) ((hm _ _).mpr ⟨hi,hj⟩)⟩

theorem Cheap.captured (hm : Cheap H W w U J) (hw : ∀ i, 0 < w i) (hj : 0 ≤ J)
    (hs : D ⊆ U) (hh : 1/20 ≤ links H w D U) :
    J ≤ 20*(debt H W w U - debt H W w (U \ D)) := by
  linarith only [debt_rows hw H W hs,hm.bill hw hs,mul_le_mul_of_nonneg_left hh hj]

theorem wing_part (H : Graph V) (hu : U ⊆ W) (i j : V) :
    wing H W i j ∩ U = wing H U i j := by
  rw [wing,wing,←adj_part H hu j,←adj_part H hu i]
  ext v
  simp only [mem_sdiff,mem_inter]
  tauto

theorem part_floor (hw : ∀ i, 0 < w i) (hu : U ⊆ W) (hr : ∀ i ∈ U, 1/4 ≤ deg H U w i)
    (hi : i ∈ U) (hj : j ∈ U) (hp : fault H W w i j < 1/100) :
    1/4 ≤ vol w (adj H W i ∩ U) ∧ 6/25 ≤ vol w (wing H W i j ∩ U) := by
  rw [adj_part H hu,wing_part H hu]
  refine ⟨hr i hi,?_⟩
  have hc : common H U w i j ≤ common H W w i j := by
    rw [common_vol,common_vol,←adj_part H hu i,←adj_part H hu j]
    exact vol_mono hw (inter_subset_inter inter_subset_left inter_subset_left)
  unfold fault at hp
  linarith only [hr j hj,wing_vol H U w i j,hc,hp,paths_nn hw H W i j,
    excess_nn hw H W (adj H W i),excess_nn hw H W (adj H W j),
    abs_nonneg (1-deg H W w i),abs_nonneg (1-deg H W w j)]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
