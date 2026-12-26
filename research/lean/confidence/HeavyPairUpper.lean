import HeavyPairLaw

/-!
# Two unrestricted weights per edge and at most one unit of budget

At unit budget the bound is attained by a single unit-weight edge.
-/
namespace Flagship.Containers.Routing.Precision.Heavy
open Finset Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H : Graph V} {W S E Y : Finset V}
variable {w : V → ℝ} {t T q a : ℝ} {r k : ℕ}
variable {A B C D : Finset V} {G : Graph V} {s M x : ℝ}


theorem two_light_times (hs : 0 ≤ s) (hst : s ≤ t) (hT : 0 ≤ T) (hu : T ≤ 1)
    (hH : ranked H (B ∪ A) (k+2)) (hw : ∀ v, 0 < w v) (hh : ∀ v ∈ A, 1 ≤ w v)
    (hl : ∀ E ∈ H, (E ∩ B).card ≤ 2) (hc : Costly H w T) :
    trial H A B w t s ∅ ≤ blend t k ((miss s 2)^T) := by
  have ht := hs.trans hst
  simp only [trial,union_empty]
  by_cases h : ∃ E ∈ H, E ⊆ A
  · obtain ⟨E,he,hA⟩ := h
    have h₁ : miss t 2 ≤ miss s 2 := by
      unfold miss
      exact sub_le_sub_left (pow_le_pow_left₀
        (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hs)))
        (sub_le_sub_left (exp_le_exp.mpr (neg_le_neg hst)) _) _) _
    have h₂ := rpow_le_rpow_of_exponent_ge (miss_pos hs (by decide : 1 ≤ 2))
      (miss_unit hs 2) hu
    rw [rpow_one] at h₂
    refine le_trans ?_ (blend_mono ht k (h₁.trans h₂))
    rw [blend_add]
    refine le_trans (Profile.monotone hs (fun v _ => (hw v).le) ?_)
      (fixed B w s (miss t (k+2))).le
    intro Y _
    exact conditional ht hw hh he subset_union_right hA (hH E he).2.2
  let f := test (pairs H A B) (active H A B) s
  have hp := pair_rank hH hl h
  have h₀ : mean B w s f ≤ (miss s 2)^T := by
    unfold f
    rw [test_mean (show active H A B ⊆ B from filter_subset _ _) hp.base]
    exact pair_product hs hw hp hT hu (sum_nonneg fun i _ => (hw i).le) (pair_cost hw hc A B)
  have he : mean B w s (fun Y => miss t k*1+(1-miss t k)*f Y) =
      blend t k (mean B w s f) := by rw [Profile.linear,fixed,mul_one,blend]
  refine le_trans ?_ (blend_mono ht k h₀)
  rw [←he]
  apply Profile.monotone hs (fun v _ => (hw v).le)
  intro S _
  rw [mul_one]
  exact test_upper ht hst hw hH hh hl h S

theorem two_light (ht : 0 ≤ t) (hT : 0 ≤ T) (hu : T ≤ 1)
    (hH : ranked H W (k+2)) (hw : ∀ v, 0 < w v)
    (hl : ∀ E ∈ H, (E.filter (fun v => w v < 1)).card ≤ 2) (hc : Costly H w T) :
    survive H W w t ≤ blend t k ((miss t 2)^T) := by
  let B := W.filter (fun v => w v < 1)
  have hB : B ⊆ W := filter_subset _ _
  have hd : Disjoint B (W \ B) := disjoint_sdiff_self_right
  have he := union_sdiff_of_subset hB
  have hh : ∀ v ∈ W \ B, 1 ≤ w v := by
    intro v hv
    obtain ⟨hW,hn⟩ := mem_sdiff.mp hv
    exact le_of_not_gt fun h => hn (mem_filter.mpr ⟨hW,h⟩)
  have hl' : ∀ E ∈ H, (E ∩ B).card ≤ 2 := by
    intro E hE
    refine le_trans (card_le_card ?_) (hl E hE)
    intro v hv
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hv
    exact mem_filter.mpr ⟨h₁,(mem_filter.mp h₂).2⟩
  have hu' := two_light_times ht le_rfl hT hu (k:=k) (H:=H) (B:=B) (by rwa [he]) hw hh hl' hc
  rwa [trial_same hd,he] at hu'

theorem two_light_power (ht : 0 ≤ t) (hT : 0 ≤ T) (hu : T ≤ 1)
    (hH : ranked H W (k+2)) (hw : ∀ v, 0 < w v)
    (hl : ∀ E ∈ H, (E.filter (fun v => w v < 1)).card ≤ 2) (hc : Costly H w T) :
    survive H W w t ≤ (1-(1-exp (-t))^(k+2))^T := by
  have h := (two_light ht hT hu hH hw hl hc).trans
    (blend_power ht k (miss_nonneg ht 2) hT hu)
  rw [blend_add] at h
  exact h

end
end Flagship.Containers.Routing.Precision.Heavy
