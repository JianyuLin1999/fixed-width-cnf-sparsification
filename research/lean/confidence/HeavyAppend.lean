import HeavyPairExact
import SpectrumUnitLower

/-!
# Appending a common set of unit points to all edges

A test using only new points pays any target up to one. All other tests can
be projected back to the original ground set without a price increase.
-/
namespace Flagship.Containers.Routing.Precision.Heavy
open Finset Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
open scoped FinsetFamily
open Spectrum
variable {H G : Graph ℕ} {W S E Y A B C D : Finset ℕ} {w u : ℕ → ℝ}
variable {t T x : ℝ} {k r : ℕ}

theorem cost_change (hb : Based H W) (hu : ∀ v, 0 < u v)
    (he : ∀ i ∈ W, u i = w i) (hc : Costly H w T) : Costly H u T := by
  refine lower hu fun G hg => (hc G (to_hits hg)).trans_eq ?_
  refine sum_congr rfl fun F hf => prod_congr rfl fun v hv => ?_
  exact (he v ((on_cover hb hg F hf).2 hv)).symm

theorem law_change (he : ∀ i ∈ W, u i = w i) (H : Graph ℕ) (t : ℝ) :
    survive H W u t = survive H W w t := by
  rw [survive,survive,mean,mean,sum_congr (s₁:=W) rfl he]
  congr 1
  refine sum_congr rfl fun X hx => ?_
  have h : Profile.line u t X = Profile.line w t X := by
    refine prod_congr rfl fun v hv => ?_
    rw [he v (mem_powerset.mp hx hv)]
  rw [h]

theorem append_cost (hw : ∀ v, 0 < w v) (hu : T ≤ 1) (hc : Costly H w T)
    (he : ∀ v ∈ A, w v = 1) : Costly (H ⊻ {A}) w T := by
  intro G hg
  by_cases h : ∃ F ∈ G, F ⊆ A
  · obtain ⟨F,hF,hA⟩ := h
    refine hu.trans (le_trans ?_ (single_le_sum (f:=fun F => ∏ v ∈ F, w v)
      (fun _ _ => prod_nonneg (fun v _ => (hw v).le)) hF))
    exact (prod_eq_one fun v hv => he v (hA hv)).ge
  let J := G.image (fun F => F \ A)
  have hj : Hits J H := by
    constructor
    · intro E hE
      obtain ⟨F,hF,hs⟩ := hg.1 _ (mem_sups.mpr ⟨E,hE,A,mem_singleton_self _,rfl⟩)
      rw [sup_eq_union] at hs
      refine ⟨_,mem_image_of_mem (fun F => F \ A) hF,?_⟩
      intro v hv
      obtain ⟨hf,ha⟩ := mem_sdiff.mp hv
      exact (mem_union.mp (hs hf)).resolve_right ha
    intro F hf
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hf
    exact sdiff_nonempty.mpr (fun hs => h ⟨D,hd,hs⟩)
  refine (hc J hj).trans ?_
  unfold J Fragments.price
  refine (sum_image_le_of_nonneg (fun _ _ => prod_nonneg (fun v _ => (hw v).le))).trans ?_
  refine le_of_eq (sum_congr rfl fun F _ => ?_)
  have hh : (∏ v ∈ F ∩ A, w v) = 1 := prod_eq_one fun v hv => he v (mem_inter.mp hv).2
  have h₀ := prod_union (show Disjoint (F \ A) (F ∩ A) from
    disjoint_sdiff_self_right.symm.mono_right inter_subset_right) (f:=w)
  rw [sdiff_union_inter,hh,mul_one] at h₀
  exact h₀.symm

end
end Flagship.Containers.Routing.Precision.Heavy
