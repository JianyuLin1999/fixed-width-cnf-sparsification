import JumpRules

/-!
# Paying for one more column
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
variable {P A : I → Finset V}

/-- Private vertices cannot supply any other hit. -/
structure SeparatedSites (L : Finset I) (P A : I → Finset V) : Prop where
  share : ∀ i ∈ L, ∀ v ∈ A i, v ∉ L.biUnion P
  own : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → ∀ v ∈ P i, v ∉ P j

theorem after_step (hs : SeparatedSites L P A) (hi : i₀ ∈ L) (hn : i₀ ∉ S₀)
    (he : pending L P A S₀ E) (hm : ¬Strike E (A i₀ \ S₀.biUnion A)) :
    Strike E (P i₀) ∧ pending L P A (insert i₀ S₀) (E \ P i₀) := by
  have hp (v : V) (hv : v ∈ E) (ha : v ∈ A i₀) : False := by
    exact hm ⟨v,hv,mem_sdiff.mpr ⟨ha,fun h => he.2.1 ⟨v,hv,h⟩⟩⟩
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨v,hv,hv'⟩ := he.2.2 i₀ hi hn
    exact ⟨v,hv,(mem_union.mp hv').resolve_right (hp v hv)⟩
  · obtain ⟨v,hv,hv'⟩ := he.1
    obtain ⟨i,h₁,h₂⟩ := mem_biUnion.mp hv'
    exact ⟨v,mem_sdiff.mpr ⟨hv,fun h => hs.share i h₁ v h₂
      (mem_biUnion.mpr ⟨i₀,hi,h⟩)⟩,hv'⟩
  · rintro ⟨v,hv,hv'⟩
    obtain ⟨i,h₁,h₂⟩ := mem_biUnion.mp hv'
    rcases mem_insert.mp h₁ with rfl|h₁
    · exact hp v (mem_sdiff.mp hv).1 h₂
    exact he.2.1 ⟨v,(mem_sdiff.mp hv).1,mem_biUnion.mpr ⟨_,h₁,h₂⟩⟩
  intro j hj hj'
  obtain ⟨v,hv,hv'⟩ := he.2.2 j hj (fun h => hj' (mem_insert_of_mem h))
  refine ⟨v,mem_sdiff.mpr ⟨hv,?_⟩,hv'⟩
  rcases mem_union.mp hv' with h|h
  · exact hs.own j hj _ hi (fun he => hj' (he.symm ▸ mem_insert_self _ _)) v h
  exact fun h' => hs.share j hj v h (mem_biUnion.mpr ⟨_,hi,h'⟩)

theorem bill_step (hw : ∀ v, 0 < w v) (hs : SeparatedSites L P A)
    (hi : i₀ ∈ L) (hn : i₀ ∉ S₀) (hpos : 0 < mass w (P i₀)) :
    bill L w P A S₀ ≤ charge w A i₀ S₀ + mass w (P i₀)*bill L w P A (insert i₀ S₀) := by
  rw [←sub_le_iff_le_add',←div_le_iff₀' hpos]
  refine le_csInf (bids_exist _ _ _ _ _) ?_
  rintro b ⟨G,hG,_,h⟩
  have off : Offer w (pending L P A (insert i₀ S₀)) b := ⟨G,hG,h⟩
  obtain ⟨K,hk,hk',pay⟩ := off.factor hw (Subset.rfl : P i₀ ⊆ P i₀)
  rw [div_le_iff₀' hpos,sub_le_iff_le_add']
  let J := singles (A i₀ \ S₀.biUnion A)
  refine bill_le hw ⟨J ∪ K,(union_bill hw J K).trans
    (add_le_add (sites_price _ _).le hk),?_,?_⟩
  · intro F hf
    exact (mem_union.mp hf).elim (fun h => singles_full h) (hk' F)
  intro E he
  by_cases hm : Strike E (A i₀ \ S₀.biUnion A)
  · obtain ⟨v,hv,hv'⟩ := hm
    exact ⟨{v},mem_union_left _ (mem_image_of_mem _ hv'),singleton_subset_iff.mpr hv⟩
  obtain ⟨hp,hr⟩ := after_step hs hi hn he hm
  obtain ⟨F,hf,hf'⟩ := pay E hp hr
  exact ⟨F,mem_union_right _ hf,hf'⟩

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
