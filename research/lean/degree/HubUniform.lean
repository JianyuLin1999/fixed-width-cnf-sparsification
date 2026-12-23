import HubLoss

/-!
# Uniform extension preserves a lower bound on price and cannot increase the loss
-/
namespace Flagship.Containers.Routing.Hub
open Finset Function Fragments
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [DecidableEq V] {H A G : Graph V} {W U E S T B : Finset V}
variable {m r l : ℕ} {a q c x κ : ℝ}

theorem make_uniform (ha : 0 ≤ a) (hq : 0 < q) (hr : ranked H W r) (hh : Heavy q x H)
    (hw : W ⊆ U) (B : Fin m → Finset V)
    (hb : ∀ i, B i ⊆ U ∧ Disjoint W (B i) ∧ r ≤ (B i).card)
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (hx : x ≤ m * (min q 1)^r) :
    ∃ A, Based A U ∧ (∀ E ∈ A, E.card = r) ∧ Heavy q x A ∧
      loss (odds a) A U ≤ loss (odds a) H W := by
  have ht (E : Finset V) (i : Fin m) : ∃ T ⊆ B i, T.card = r - E.card :=
    exists_subset_card_eq ((Nat.sub_le _ _).trans (hb i).2.2)
  choose T hs ht using ht
  let A := H.biUnion fun E => univ.image fun i => E ∪ T E i
  have he (D : Finset V) (hD : D ∈ A) :
      D.Nonempty ∧ D ⊆ U ∧ D.card = r ∧ ∃ F ∈ H, F ⊆ D := by
    obtain ⟨E,hE,hi⟩ := mem_biUnion.mp hD
    obtain ⟨i,_,rfl⟩ := mem_image.mp hi
    obtain ⟨hn,hW,hl⟩ := hr E hE
    refine ⟨hn.mono subset_union_left,union_subset (hW.trans hw)
      ((hs E i).trans (hb i).1),?_,E,hE,subset_union_left⟩
    rw [card_union_of_disjoint ((hb i).2.1.mono hW (hs E i)),ht,Nat.add_sub_of_le hl]
  have hA : ranked A U r :=
    fun D h => ⟨(he D h).1,(he D h).2.1,(he D h).2.2.1.le⟩
  refine ⟨A,hA.base,fun D h => (he D h).2.2.1,extend_heavy hq hh hA B hd ?_ hx,
    smaller ha hw hr.base hA.base (fun D h => (he D h).2.2.2)⟩
  intro E hE i
  exact ⟨E ∪ T E i,mem_biUnion.mpr
    ⟨E,hE,mem_image_of_mem (fun j => E ∪ T E j) (mem_univ i)⟩,
    union_subset_union Subset.rfl (hs E i)⟩

end
end Flagship.Containers.Routing.Hub
