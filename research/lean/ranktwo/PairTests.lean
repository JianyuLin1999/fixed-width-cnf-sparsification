import CapacityCut
import FragmentCover

/-!
# Real capacities and integral tests on a bipartite graph
-/
namespace Flagship.Containers.Routing.Pair
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H : Graph V} {L R A B W : Finset V}
variable {w : V → ℝ} {t T : ℝ}

def Cross (H : Graph V) (L R : Finset V) : Prop :=
  Disjoint L R ∧ ∀ E ∈ H, ∃ i ∈ L, ∃ j ∈ R, E = {i,j}

def cap (H : Graph V) (w : V → ℝ) (i j : V) : ℝ :=
  if ({i,j} : Finset V) ∈ H then w i * w j else 0

def crossTests (H : Graph V) (A B : Finset V) : Graph V :=
  ((A ×ˢ B).filter (fun e => ({e.1,e.2} : Finset V) ∈ H)).image (fun e => {e.1,e.2})

theorem cross_cost (hw : ∀ i, 0 < w i) (hd : Disjoint A B) (H : Graph V) :
    price w (crossTests H A B) ≤ ∑ i ∈ A, ∑ j ∈ B, cap H w i j := by
  unfold price crossTests
  refine (sum_image_le_of_nonneg (fun F _ => prod_nonneg (fun i _ => (hw i).le))).trans_eq ?_
  rw [sum_filter,sum_product]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  have h : i ≠ j := fun h => disjoint_left.mp hd hi (h.symm ▸ hj)
  simp [cap,prod_pair h]

theorem pin_cost (hw : ∀ i, 0 < w i) (A : Finset V) :
    price w (pins A) ≤ ∑ i ∈ A, w i := by
  unfold price pins
  apply (sum_image_le_of_nonneg (fun F _ => prod_nonneg (fun i _ => (hw i).le))).trans_eq
  exact sum_congr rfl fun _ _ => prod_singleton _ _

theorem cut_cover (hc : Cross H L R) (A B : Finset V) :
    let G := (pins (L \ A) ∪ pins B) ∪ crossTests H A (R \ B)
    (∀ E ∈ H, ∃ F ∈ G, F ⊆ E) ∧ ∀ F ∈ G, F.Nonempty := by
  dsimp only
  constructor
  · intro E he
    obtain ⟨i,hi,j,hj,rfl⟩ := hc.2 E he
    by_cases ha : i ∈ A
    · by_cases hb : j ∈ B
      · refine ⟨{j},mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨j,hb,rfl⟩)),?_⟩
        simp
      · refine ⟨{i,j},mem_union_right _ (mem_image.mpr ⟨(i,j),?_,rfl⟩),Subset.rfl⟩
        exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_sdiff.mpr ⟨hj,hb⟩⟩,he⟩
    · refine ⟨{i},mem_union_left _ (mem_union_left _
        (mem_image.mpr ⟨i,mem_sdiff.mpr ⟨hi,ha⟩,rfl⟩)),?_⟩
      simp
  intro F hf
  rcases mem_union.mp hf with hh|hh
  · rcases mem_union.mp hh with h|h <;>
      obtain ⟨i,_,rfl⟩ := mem_image.mp h <;> exact singleton_nonempty _
  · obtain ⟨e,_,rfl⟩ := mem_image.mp hh
    exact insert_nonempty _ _

end
end Flagship.Containers.Routing.Pair
