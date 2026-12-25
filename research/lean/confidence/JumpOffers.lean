import JumpValue

/-!
# Tests for a family of simultaneous hits
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Onset
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable {L R S₀ : Finset I} {i₀ j₀ : I} {u : I → ℝ} {f g : Finset I → ℝ}
def allHit (L : Finset I) (A : I → Finset V) (E : Finset V) :=
  ∀ i ∈ L, Strike E (A i)

variable {A : I → Finset V}

omit [DecidableEq I] in
theorem separated_offer (hw : ∀ v, 0 < w v)
    (hd : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → ∀ v ∈ A i, v ∉ A j) :
    Offer w (allHit L A) (∏ i ∈ L, mass w (A i)) := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    rw [prod_empty]
    exact one_offer _ _
  | @insert i L hi ih =>
    specialize ih fun j hj k hk => hd j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)
    obtain ⟨G,hg,_,hp⟩ := ih.factor hw (Subset.rfl : A i ⊆ A i)
    rw [prod_insert hi]
    refine ⟨G,hg,fun E he => hp _ (he i (mem_insert_self _ _)) ?_⟩
    intro j hj
    obtain ⟨v,hv,hv'⟩ := he j (mem_insert_of_mem hj)
    have hne : j ≠ i := fun h => hi (h ▸ hj)
    exact ⟨v,mem_sdiff.mpr ⟨hv,hd _ (mem_insert_of_mem hj) _ (mem_insert_self i L)
      hne v hv'⟩,hv'⟩

theorem product_offer (hw : ∀ v, 0 < w v) (L : Finset I) (A : I → Finset V) :
    Offer w (allHit L A)
      (mass w (twice (L.biUnion A) A L) + ∏ i ∈ L, mass w (own L A i)) := by
  have hd (i) (hi : i ∈ L) (j) (_ : j ∈ L) (hne : i ≠ j)
      (v) (hv : v ∈ own L A i) (hv' : v ∈ own L A j) : False :=
    own_only hv' hi hne (mem_sdiff.mp hv).1
  obtain ⟨G,hg,hp⟩ := separated_offer hw (A:=own L A) hd
  let S := twice (L.biUnion A) A L
  refine ⟨singles S ∪ G,(union_bill hw _ _).trans (add_le_add (sites_price _ _).le hg),?_⟩
  intro E he
  by_cases hs : Strike E S
  · obtain ⟨v,hv,hv'⟩ := hs
    exact ⟨{v},mem_union_left _ (mem_image_of_mem _ hv'),singleton_subset_iff.mpr hv⟩
  have ho : allHit L (own L A) E := by
    intro i hi
    obtain ⟨v,hv,hv'⟩ := he i hi
    refine ⟨v,hv,mem_sdiff.mpr ⟨hv',?_⟩⟩
    intro h
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp h
    exact hs ⟨v,hv,twice_of (mem_biUnion.mpr ⟨_,hi,hv'⟩) hi (mem_of_mem_erase hj)
      (mem_erase.mp hj).1.symm hv' h⟩
  obtain ⟨F,hf,hf'⟩ := hp _ ho
  exact ⟨F,mem_union_right _ hf,hf'⟩

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
