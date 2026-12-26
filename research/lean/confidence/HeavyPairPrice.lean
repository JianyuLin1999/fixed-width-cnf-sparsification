import HeavySmall

/-!
# Project onto the light coordinates after removing all singleton sites
-/
namespace Flagship.Containers.Routing.Precision.Heavy
open Finset Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H : Graph V} {W S E Y : Finset V}
variable {w : V → ℝ} {t T q a : ℝ} {r k : ℕ}
variable {A B C D : Finset V} {G : Graph V} {s M x : ℝ}

def pairs (H : Graph V) (A B : Finset V) : Graph V :=
  (outside H (active H A B)).image (fun E => E ∩ B)

theorem pair_cost (hw : ∀ v, 0 < w v) (hc : Costly H w T) (A B : Finset V) :
    Costly (pairs H A B) w (T-∑ v ∈ active H A B, w v) := by
  intro G hg
  refine outside_budget hw hc (active H A B) G ⟨?_,hg.2⟩
  intro E he
  obtain ⟨F,hf,hs⟩ := hg.1 _ (mem_image_of_mem (fun E => E ∩ B) he)
  exact ⟨F,hf,hs.trans inter_subset_left⟩

theorem pair_size (hH : ranked H (B ∪ A) r) (hl : ∀ E ∈ H, (E ∩ B).card ≤ 2)
    (hn : ¬∃ E ∈ H, E ⊆ A) (he : E ∈ outside H (active H A B)) : (E ∩ B).card = 2 := by
  obtain ⟨hE,hD⟩ := mem_filter.mp he
  have hu := hl E hE
  by_contra h
  have h₁ : (E ∩ B).card ≤ 1 := by omega
  obtain ⟨v,hv,hvA⟩ := not_subset.mp (fun hs => hn ⟨E,hE,hs⟩)
  have hvB := (mem_union.mp ((hH E hE).2.1 hv)).resolve_right hvA
  have hs : E.erase v ⊆ A := by
    intro u hu
    obtain ⟨hne,hEu⟩ := mem_erase.mp hu
    apply (mem_union.mp ((hH E hE).2.1 hEu)).resolve_left
    exact fun huB => hne (card_le_one.mp h₁
      u (mem_inter.mpr ⟨hEu,huB⟩) v (mem_inter.mpr ⟨hv,hvB⟩))
  exact disjoint_left.mp hD hv (mem_filter.mpr ⟨hvB,E,hE,hv,hs⟩)

theorem pair_rank (hH : ranked H (B ∪ A) r) (hl : ∀ E ∈ H, (E ∩ B).card ≤ 2)
    (hn : ¬∃ E ∈ H, E ⊆ A) :
    ranked (pairs H A B) (B \ active H A B) 2 := by
  intro F hf
  obtain ⟨E,he,rfl⟩ := mem_image.mp hf
  have hs := pair_size hH hl hn he
  refine ⟨card_pos.mp (by omega),?_,hs.le⟩
  intro v hv
  obtain ⟨hu,hb⟩ := mem_inter.mp hv
  exact mem_sdiff.mpr ⟨hb,disjoint_left.mp (mem_filter.mp he).2 hu⟩

theorem pair_trigger (ht : 0 ≤ t) (hw : ∀ v, 0 < w v)
    (hH : ranked H (B ∪ A) (k+2)) (hh : ∀ v ∈ A, 1 ≤ w v)
    (hl : ∀ E ∈ H, (E ∩ B).card ≤ 2) (hn : ¬∃ E ∈ H, E ⊆ A)
    (hS : ¬Legal (pairs H A B) S) :
    mean A w t (fun X => okay H (S ∪ X)) ≤ miss t k := by
  unfold Legal at hS
  push Not at hS
  obtain ⟨F,hF,hsub⟩ := hS
  obtain ⟨E,he,rfl⟩ := mem_image.mp hF
  have hE := (mem_filter.mp he).1
  have hA : E \ B ⊆ A := by
    intro v hv
    obtain ⟨hvE,hvB⟩ := mem_sdiff.mp hv
    exact (mem_union.mp ((hH E hE).2.1 hvE)).resolve_left hvB
  have hu : E ⊆ S ∪ E \ B := by
    exact (sdiff_union_inter E B).symm.subset.trans
      (union_subset subset_union_right (hsub.trans subset_union_left))
  apply conditional ht hw hh hE hu hA
  have hi := pair_size hH hl hn he
  have hj := card_sdiff_add_card_inter E B
  have hk := (hH E hE).2.2
  omega

end
end Flagship.Containers.Routing.Precision.Heavy
