import PivotSharp
import PivotSupply

/-!
# Averaging over the labels of a single layer
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}


variable {σ : Equiv.Perm (Fin n)}

theorem layer_fixed (σ : Equiv.Perm (Fin n)) (s : ℕ) :
    (layer n s).image (Finset.map σ.toEmbedding) = layer n s := by
  refine eq_of_subset_of_card_le ?_ (card_image_of_injective _ (Finset.map_injective _)).ge
  intro U hu
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hu
  exact mem_powersetCard.mpr ⟨subset_univ _,(card_map ..).trans (mem_powersetCard.mp ht).2⟩

theorem layer_sum (σ : Equiv.Perm (Fin n)) (s : ℕ) (f : Finset (Fin n) → ℝ) :
    (∑ U ∈ layer n s, f (U.map σ.toEmbedding)) = ∑ U ∈ layer n s, f U := by
  conv_rhs => rw [← layer_fixed σ s]
  exact (sum_image (Finset.map_injective _).injOn).symm

theorem relabel_coin (σ : Equiv.Perm (Fin n)) (p : ℝ) (f : Host n → ℝ) :
    (coin (pairs n) p fun H => f (relabel H σ)) = coin (pairs n) p f := by
  conv_rhs => rw [show pairs n = (pairs n).image (Finset.map σ.toEmbedding) from
    (layer_fixed σ 2).symm]
  exact (coin_push (Finset.map_injective _) _ _ _).symm

theorem perm_equicard (h : S.card = T.card) :
    ∃ σ : Equiv.Perm (Fin n), S.map σ.toEmbedding = T := by
  let e := equivOfCardEq h
  refine ⟨Equiv.extendSubtype e,eq_of_subset_of_card_le ?_ (by rw [card_map,h])⟩
  intro v hv
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hv
  exact Equiv.extendSubtype_mem e u hu

theorem uniform_perm_sum (h : S.card = T.card) (f : Finset (Fin n) → ℝ) :
    (∑ σ : Equiv.Perm (Fin n), f (S.map σ.toEmbedding)) =
      ∑ σ : Equiv.Perm (Fin n), f (T.map σ.toEmbedding) := by
  obtain ⟨π,rfl⟩ := perm_equicard h
  refine Fintype.sum_equiv (Equiv.mulRight π) (fun σ => f (S.map (π.toEmbedding.trans
    σ.toEmbedding))) (fun σ => f (S.map σ.toEmbedding)) (fun _ => rfl) |>.symm |>.trans ?_
  simp only [Finset.map_map]

abbrev permCount (n : ℕ) := (Fintype.card (Equiv.Perm (Fin n)):ℝ)

theorem permCount_pos (n : ℕ) : 0 < permCount n := by unfold permCount;positivity

theorem uniform_sum (h : S.card = s) (f : Finset (Fin n) → ℝ) :
    (layer n s).card * (∑ σ : Equiv.Perm (Fin n), f (S.map σ.toEmbedding)) =
      permCount n * ∑ T ∈ layer n s, f T := by
  have hh (T) (ht : T ∈ layer n s) := uniform_perm_sum
    (h.trans (mem_powersetCard.mp ht).2.symm) f
  have hu := sum_congr rfl hh
  rw [sum_const,nsmul_eq_mul,sum_comm (s:=layer n s)] at hu
  simpa only [layer_sum,sum_const,nsmul_eq_mul,card_univ] using hu


end
end Flagship.Containers.Routing.Universality.Pivot
