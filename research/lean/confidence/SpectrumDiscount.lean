import SpectrumMass

/-!
# What a discounted optimum leaves on its complement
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

theorem remainder_budget (hw : ∀ v, 0 < w v) (hc : Costly H w T)
    (hg : Best H W w a G) (ha : 0 ≤ a) (hK : Covers K (outside H (sites G W))) :
    T - mass w (sites G W) ≤ adjusted (W \ sites G W) w a K := by
  let S := sites G W
  let R := sites K (W \ S)
  let A := singles S ∪ K
  have hs : S ⊆ W := sites_in _ _
  have h₁ : Covers A H := by
    refine ⟨(recover (to_hits hK)).1,?_⟩
    intro F hf
    rcases mem_union.mp hf with h|h
    · exact hg.1.2 _ (sites_sub _ _ h)
    obtain ⟨hn,E,he,he'⟩ := hK.2 _ h
    exact ⟨hn,E,(mem_filter.mp he).1,he'⟩
  have hr : R ⊆ W \ S := sites_in _ _
  have h₂ : S ∪ R ⊆ sites A W := by
    intro v hv
    rcases mem_union.mp hv with h|h
    · exact mem_filter.mpr ⟨hs h,mem_union_left _ (mem_image_of_mem _ h)⟩
    exact mem_filter.mpr ⟨(mem_sdiff.mp (hr h)).1,mem_union_right _ (mem_filter.mp h).2⟩
  have h₃ := mass_mono hw h₂
  rw [mass_add (disjoint_left.mpr (fun _ hv h => (mem_sdiff.mp (hr h)).2 hv))] at h₃
  have h₄ := mul_le_mul_of_nonneg_left h₃ ha
  have h₅ := union_bill hw (singles S) K
  rw [sites_price] at h₅
  have h₆ := hg.2 A h₁
  unfold adjusted at h₆ ⊢
  unfold mass at h₄ ⊢
  unfold A at h₆ h₄
  unfold R at h₄
  unfold S at h₄ h₅ h₆
  linarith only [h₄,h₅,h₆,hc _ (to_hits hg.1)]

theorem remainder_scale (hw : ∀ v, 0 < w v) (hr : ranked H W r)
    (hc : Costly H w T) (hg : Best H W w a G) (ha : 0 ≤ a) (hb : 1+a ≤ b) :
    Costly (outside H (sites G W)) (fun v => b*w v)
      (b*(1+a)*(T-mass w (sites G W))) := by
  have hb' : 1 ≤ b := by linarith
  have hpos : 0 < b := by linarith
  apply lower (fun v => mul_pos hpos (hw v))
  intro K hK
  let U := W \ sites G W
  let R := sites K U
  let J := K \ singles R
  have h₁ : b^2 * Fragments.price w J ≤ Fragments.price (fun v => b*w v) J :=
    gain hw hb' (fun _ hf => large_size (outside_rank hr _).base hK hf)
  have h₂ := cost_rest (sites_sub K U) (fun v => b*w v)
  rw [←mul_sum] at h₂
  have h₃ := cost_rest (sites_sub K U) w
  have h₄ : T - mass w (sites G W) ≤ (1-a)*mass w R + Fragments.price w J := by
    have h := remainder_budget hw hc hg ha hK
    unfold J R U mass
    unfold U at h₃
    unfold adjusted mass at h
    linarith only [h,h₃]
  have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ b*(1+a) by positivity)
  have h₆ := mul_nonneg (mul_nonneg hpos.le (sq_nonneg a)) (mass_nn hw R)
  have h₇ := mul_nonneg (mul_nonneg hpos.le (sub_nonneg.mpr hb)) (nn hw J)
  change Fragments.price (fun v => b*w v) J + b*mass w R = _ at h₂
  linarith only [h₁,h₂,h₅,h₆,h₇]

end
end Flagship.Containers.Routing.Precision.Spectrum
