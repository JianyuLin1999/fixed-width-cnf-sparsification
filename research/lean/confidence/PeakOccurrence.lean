import PeakRectangle

/-!
# Independence between the parts of the lower construction
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}
variable {γ ρ θ ξ η ζ μ σ : ℝ}

open scoped FinsetFamily

theorem legal_product (hd : Disjoint W U) (hr : ranked H W i) (hr' : ranked K U j)
    (hx : X ⊆ W) (hy : Y ⊆ U) :
    Legal (H ⊻ K) (X ∪ Y) ↔ Legal H X ∨ Legal K Y := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨h₁,h₂⟩ := hn
    unfold Legal at h₁ h₂
    push Not at h₁ h₂
    obtain ⟨E,he,hs⟩ := h₁
    obtain ⟨F,hf,hs'⟩ := h₂
    exact h _ (mem_sups.mpr ⟨E,he,F,hf,rfl⟩) (union_subset_union hs hs')
  intro h D hD hs
  obtain ⟨E,he,F,hf,rfl⟩ := mem_sups.mp hD
  obtain ⟨h₁,h₂⟩ := union_subset_iff.mp hs
  rcases h with h|h
  · apply h E he
    intro v hv
    exact (mem_union.mp (h₁ hv)).resolve_right (disjoint_left.mp
      (hd.mono (hr E he).2.1 hy) hv)
  apply h F hf
  intro v hv
  exact (mem_union.mp (h₂ hv)).resolve_left (disjoint_left.mp
    (hd.symm.mono (hr' F hf).2.1 hx) hv)

omit [DecidableEq V] in
theorem complement (W : Finset V) (w : V → ℝ) (t : ℝ) (H : Graph V) :
    1 - survive H W w t = mean W w t (fun X => 1 - okay H X) := by
  have hh := Profile.linear W w t 1 (-1) (fun _ => 1) (okay H)
  rw [Profile.fixed] at hh
  simpa only [one_mul,neg_one_mul,←sub_eq_add_neg,survive] using hh.symm

theorem occurs (hd : Disjoint W U) (hr : ranked H W i) (hr' : ranked K U j)
    (w : V → ℝ) (t : ℝ) :
    1 - survive (H ⊻ K) (W ∪ U) w t = (1-survive H W w t)*(1-survive K U w t) := by
  rw [complement,Profile.blocks hd,mul_comm,complement W,←Profile.times]
  apply Profile.same _ w t
  intro X hx
  rw [mul_comm,complement U,←Profile.times]
  apply Profile.same _ w t
  intro Y hy
  simp only [okay,legal_product hd hr hr' hx hy]
  split_ifs <;> norm_num <;> tauto

theorem all_single (S : Finset V) (w : V → ℝ) (t : ℝ) :
    survive (singles S) S w t = Real.exp (-(t*∑ v ∈ S, w v)) := by
  rw [←Profile.missing (show S ⊆ S from Subset.rfl) w t]
  apply Profile.same _ w t
  intro X _
  have he : Legal (singles S) X ↔ Disjoint S X := by
    constructor
    · intro h
      exact disjoint_left.mpr fun v hv hv' =>
        h _ (mem_image_of_mem (fun v => ({v}:Finset V)) hv) (singleton_subset_iff.mpr hv')
    intro h F hf hs
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
    exact disjoint_left.mp h hv (singleton_subset_iff.mp hs)
  simp only [okay,he]

end
end Flagship.Containers.Routing.Precision
