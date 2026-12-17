import HullGraph

/-!
# Subset indexing bounds for the polynomial of distinct unions
-/
namespace Flagship.Containers.Fragments
open Finset Function
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G T : Graph V} {X Y F D E Q : Finset V}
variable {q w : V → ℝ} {b t z a : ℝ} {k r n : ℕ}


namespace Growth
variable {U W P R S : Finset V} {x u : V} {c h p m : ℝ}


theorem hull_edge (hf : F ∈ G) : F ∈ hull G :=
  in_hull.mpr fun _ hv => ⟨F,hf,hv,Subset.rfl⟩

theorem plus (hp : 0 ≤ p) (ha : T ⊆ G)
    (he : ∀ F ∈ T, F.Nonempty ∧ F.card = k) :
    1 + T.card*p^k ≤ ordinary G p := by
  have hs : insert ∅ T ⊆ hull G := by
    intro F hf
    rcases mem_insert.mp hf with rfl|h
    · exact empty_in _
    exact hull_edge (ha h)
  have hn : ∅ ∉ T := fun h => not_nonempty_empty (he ∅ h).1
  have hl := sum_le_sum_of_subset_of_nonneg (f:=fun F => p^F.card) hs
    (fun _ _ _ => by positivity)
  rw [sum_insert hn,card_empty,pow_zero,sum_congr (s₁:=T) rfl
    (g:=fun _ => p^k) (fun F hf => by rw [(he F hf).2]),sum_const,nsmul_eq_mul] at hl
  exact hl

theorem indexed {ι : Type*} (U : Finset ι) (g : ι → Finset V) (leaf : ι → V)
    (hg : ∀ i ∈ U, g i ∈ G) (hh : ∀ i ∈ U, ∀ j ∈ U, leaf i ∈ g j ↔ i = j)
    (hl : ∀ i ∈ U, g i ⊆ insert (leaf i) X)
    (hp : 0 < p) (hp' : p ≤ 1) :
    p^X.card * (1+p)^U.card ≤ ordinary G p := by
  let f := fun S : Finset ι => S.biUnion g
  have h (i : ι) (hi : i ∈ U) (S : Finset ι) (hs : S ∈ U.powerset) :
      leaf i ∈ f S ↔ i ∈ S := by
    simp only [f,mem_biUnion]
    exact ⟨fun ⟨j,hj,h₁⟩ => ((hh i hi j (mem_powerset.mp hs hj)).mp h₁).symm ▸ hj,
      fun h' => ⟨i,h',(hh i hi i hi).mpr rfl⟩⟩
  have hinj : Set.InjOn f (↑U.powerset : Set (Finset ι)) := by
    intro S hs R hr he
    apply Subset.antisymm
    · intro i hi
      have hh' := mem_powerset.mp hs hi
      rwa [←h i hh' R hr,←he,h i hh' S hs]
    intro i hi
    have hh' := mem_powerset.mp hr hi
    rwa [←h i hh' S hs,he,h i hh' R hr]
  have hu : U.powerset.image f ⊆ hull G := by
    intro Y hy
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hy
    refine in_hull.mpr fun v hv => ?_
    obtain ⟨i,hi,hv'⟩ := mem_biUnion.mp hv
    exact ⟨g i,hg i (mem_powerset.mp hs hi),hv',fun _ h' => mem_biUnion.mpr ⟨i,hi,h'⟩⟩
  have hc (S : Finset ι) (hs : S ∈ U.powerset) : (f S).card ≤ X.card + S.card := by
    refine (card_le_card (show f S ⊆ X ∪ S.image leaf from ?_)).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
    intro v hv
    obtain ⟨i,hi,hv'⟩ := mem_biUnion.mp hv
    rcases mem_insert.mp (hl i (mem_powerset.mp hs hi) hv') with rfl|h'
    · exact mem_union_right _ (mem_image_of_mem _ hi)
    exact mem_union_left _ h'
  have hv := sum_le_sum_of_subset_of_nonneg (f:=fun F => p^F.card) hu
    (fun _ _ _ => by positivity)
  rw [sum_image hinj] at hv
  rw [←binomial,mul_sum]
  refine le_trans (sum_le_sum fun S hs => ?_) hv
  rw [←pow_add]
  exact pow_le_pow_of_le_one hp.le hp' (hc S hs)


end Growth
end
end Flagship.Containers.Fragments
