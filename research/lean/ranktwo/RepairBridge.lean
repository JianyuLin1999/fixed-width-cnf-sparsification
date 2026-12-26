import RepairSeparate
import RepairSymmetric
import RepairEstimate

/-!
# Upper estimates for the splitting and block operations
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

theorem parts_price (hr : ranked H X 2) (hd : Disjoint A B) (w : V → ℝ) :
    Fragments.price w (induced H (A ∪ B) \ parts H A B) = links H w A B := by
  let G := induced H (A ∪ B) \ parts H A B
  have h₁ : links G w A A = 0 := by
    apply links_vanish
    intro i hi j hj h
    obtain ⟨he,hn⟩ := mem_sdiff.mp h
    exact hn (mem_union_left _ (mem_filter.mpr
      ⟨(mem_filter.mp he).1,insert_subset hi (singleton_subset_iff.mpr hj)⟩))
  have h₂ : links G w B B = 0 := by
    apply links_vanish
    intro i hi j hj h
    obtain ⟨he,hn⟩ := mem_sdiff.mp h
    exact hn (mem_union_right _ (mem_filter.mpr
      ⟨(mem_filter.mp he).1,insert_subset hi (singleton_subset_iff.mpr hj)⟩))
  have h₃ : links G w (A ∪ B) (A ∪ B) = 2*Fragments.price w G :=
    cross_total (rank_sub (induced_rank hr _) sdiff_subset) (parts_free _ _ _) w
  have h₄ : links G w A B = links H w A B := parts_cross H hd w
  rw [links_union hd,h₁,h₂,h₄] at h₃
  change Fragments.price w G = _
  linarith only [h₃]

theorem estimate_split (hw : ∀ i, 0 < w i) (ht : 0 < t) (hr : ranked H X 2)
    (hd : Disjoint A B) (ha : Estimate (induced H A) A w t a)
    (hb : Estimate (induced H B) B w t b) :
    Estimate (induced H (A ∪ B)) (A ∪ B) w t (a+b+2*links H w A B) := by
  have ha' := induced_rank hr A
  have hb' := induced_rank hr B
  have he : Estimate (parts H A B) (A ∪ B) w t (a+b) :=
    ha.join hb hw ht ha'.base hb'.base hd
  have hh := he.edit hw ht (induced_rank hr (A ∪ B)) (disjoint_rank ha' hb').base
    (parts_free H A B)
  have hz : parts H A B \ induced H (A ∪ B) = ∅ := by
    exact Finset.sdiff_eq_empty_iff_subset.mpr (parts_sub H A B)
  rw [hz,parts_price hr hd,show Fragments.price w ∅ = 0 by simp [Fragments.price],add_zero] at hh
  exact hh

theorem estimate_block (hw : ∀ i, 0 < w i) (ht : 0 < t) (hr : ranked H X 2)
    (hd : Disjoint A B) (hf : Free H (A ∪ B)) :
    Estimate (induced H (A ∪ B)) (A ∪ B) w t (offer H w A B) := by
  have hg := induced_rank hr (A ∪ B)
  have he := (estimate_rectangle hw ht hd).edit hw ht hg (rectangle_rank hd).base
    (free_sub (induced_free hf) sdiff_subset)
  rw [←offer_eq hg (induced_free hf) hd] at he
  have hh := induced_agrees H (A ∪ B)
  have ha : A ⊆ A ∪ B := subset_union_left
  have hb : B ⊆ A ∪ B := subset_union_right
  rw [offer,hh.links_eq ha ha,hh.links_eq hb hb,hh.links_eq ha hb]
  exact he

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
