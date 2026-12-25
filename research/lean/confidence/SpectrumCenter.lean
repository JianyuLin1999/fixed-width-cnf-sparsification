import SpectrumTwo

/-!
# A cover contained in the union of three others
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

theorem center_total (hw : ∀ v, 0 < w v) (hc : Costly H w T)
    (hb : Pure H W w T B) (hd : Pure H W w T D) (hf : Pure H W w T F)
    (hs : Pure H W w T S) (hbd : B ≠ D) (hbf : B ≠ F) (hbs : B ≠ S)
    (h : B ⊆ D ∪ F ∪ S) :
    3/2 ≤ T ∧ 2-T ≤ mass w (B ∩ S) ∧
      1 + mass w ((D ∩ F) ∩ B) ≤ mass w (D ∩ B) + mass w (F ∩ B) := by
  have h₀ : B ⊆ (D ∩ B ∪ F ∩ B) ∪ (B ∩ S) := by
    intro v hv
    have := h hv
    simp only [mem_union,mem_inter,hv,true_and,and_true] at *
    exact this
  have h₁ : mass w (D ∩ B ∪ F ∩ B) + mass w ((D ∩ F) ∩ B) =
      mass w (D ∩ B) + mass w (F ∩ B) := by
    have he : D ∩ B ∩ (F ∩ B) = D ∩ F ∩ B := by ext; simp
    rw [←he]
    unfold mass
    exact sum_union_inter
  have hu := (mass_mono hw h₀).trans (mass_union hw _ _)
  have h₂ : mass w B = T := hb.2.1
  have h₃ := common_bound hw hc hd hb hbd.symm
  have h₄ := common_bound hw hc hf hb hbf.symm
  have h₅ := common_bound hw hc hb hs hbs
  have h₆ := mass_nn hw ((D ∩ F) ∩ B)
  exact ⟨by linarith,by linarith,by linarith⟩

theorem weak_pair {u v d : ℝ} (hd : 2/7 ≤ d) (hd' : d ≤ 4/7)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v+2*d ≤ 15/7) : d+u*v < 1 := by
  have h₁ : u*v ≤ (15/14-d)^2 := by
    have he := mul_nonneg (show 0 ≤ 15/7-2*d-(u+v) by linarith)
      (show 0 ≤ 15/7-2*d+(u+v) by linarith)
    nlinarith [sq_nonneg (u-v)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hd')]

theorem center_small (hw : ∀ v, 0 < w v) (hc : Costly H w T)
    (hb : Pure H W w T B) (hd : Pure H W w T D) (hf : Pure H W w T F)
    (hs : Pure H W w T S) (hbd : B ≠ D) (hbf : B ≠ F) (hbs : B ≠ S)
    (hdf : D ≠ F) (h : B ⊆ D ∪ F ∪ S) (ht : T ≤ 11/7) :
    mass w (D ∩ F) < 3/7 := by
  have h₁ := (center_total hw hc hb hd hf hs hbd hbf hbs h).2.2
  have h₂ := common_bound hw hc hd hb hbd.symm
  have h₃ := common_bound hw hc hf hb hbf.symm
  have h₄ := common_bound hw hc hd hf hdf
  have h₅ := mass_split (D ∩ F) B w
  have he : (D ∩ F) \ B = (D \ B) ∩ (F \ B) := by ext; simp; tauto
  rw [he] at h₅
  have h₆ := mass_split (D \ B) (F \ B) w
  have h₇ := mass_split (F \ B) (D \ B) w
  rw [inter_comm] at h₇
  have h₈ := mass_split D B w
  have h₉ := mass_split F B w
  have hd' : mass w D = T := hd.2.1
  have hf' : mass w F = T := hf.2.1
  by_contra! ho
  apply (link_pair hw hc hb hd hf hbd hbf (by linarith)).not_gt
  apply weak_pair
  · linarith
  · linarith [mass_nn hw (D ∩ F ∩ B)]
  · exact mass_nn hw _
  · exact mass_nn hw _
  linarith [mass_nn hw (D ∩ F ∩ B)]

end
end Flagship.Containers.Routing.Precision.Spectrum
