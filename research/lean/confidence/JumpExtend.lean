import JumpAccount

/-!
# Extending a purchase across one more leaf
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
variable {C : I → Finset V} {m : ℝ}

theorem remain_insert (B : Finset V) (C : I → Finset V) (R : Finset I) (i : I) :
    remain B C (insert i R) = remain B C R \ C i := by
  ext v
  simp [remain]
  grind

theorem extend (hw : ∀ v, 0 < w v) (hl : Light w L (outer B C) ε)
    (hm : 0 ≤ m) (hR : R ⊆ L) (hi : i₀ ∉ R)
    (h : funds w B C L (insert i₀ R) m b) :
    funds w B C L R m (m*mass w (remain B C (insert i₀ R))*
      discountRate w (outer B C) R*cut w B C i₀ + b) := by
  obtain ⟨G,hG,hG',hg⟩ := h
  obtain ⟨K,hK,hK',hk⟩ := ((hl.restrict hR).discount hw).factor hw
    (show remain B C R ∩ C i₀ ⊆ B from inter_subset_left.trans sdiff_subset)
  refine ⟨K ∪ G,fun F hf => (mem_union.mp hf).elim (hK' F) (hG F),?_,?_⟩
  · intro E he
    by_cases h : Strike E (remain B C R ∩ C i₀)
    · obtain ⟨F,hf,hf'⟩ := hk E h (residual_hits he hR)
      exact ⟨F,mem_union_left _ hf,hf'⟩
    have hb : B ∩ (insert i₀ R).biUnion C = B ∩ R.biUnion C ∪ B ∩ C i₀ := by
      ext; simp; grind
    have hn := skipped he.2.2.2 h
    have hh : ¬Strike E (B ∩ (insert i₀ R).biUnion C) := by
      rw [hb]
      rintro ⟨v,hv,hv'⟩
      exact (mem_union.mp hv').elim (fun h => he.2.2.2 ⟨v,hv,h⟩) (fun h => hn ⟨v,hv,h⟩)
    obtain ⟨F,hf,hf'⟩ := hG' E ⟨he.1,he.2.1,he.2.2.1,hh⟩
    exact ⟨F,mem_union_right _ hf,hf'⟩
  have he : discountRate w (outer B C) (insert i₀ R) =
      (1-cut w B C i₀) * discountRate w (outer B C) R := prod_insert hi
  have h₁ := mass_split (remain B C R) (C i₀) w
  rw [←remain_insert] at h₁
  rw [he] at hg
  conv_rhs => rw [←h₁]
  linarith only [hg,mul_le_mul_of_nonneg_left hK hm,
    mul_le_mul_of_nonneg_left (union_bill hw K G) hm]

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
