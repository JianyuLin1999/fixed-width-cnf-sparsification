import EnvelopeWeight

/-!
# Each label set is decoded using the fixed target
-/
namespace Flagship.Containers.Routing.Envelope
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R d₀ : ℝ} {m k n r i h s l j d : ℕ} {v : V}
theorem mail (hp : 0 < p) (ht : 0 ≤ t) (hq : 0 ≤ q) (ha : 262144*q ≤ a) (hk : k ≤ 2*s)
    (hr : ranked H W k)
    (he : X ∈ window H W t p z) (hf : F ∈ remain H (low H W X t p s) X) :
    ∃ Y ∈ window H W t p (z+4*k), ∃ T,
      (⟨T,F⟩ : (_ : Finset V) × Finset V) ∈ book H W Y t p (k-s) ∧
      Y \ F = X ∧ weight H W a t p X * q^F.card ≤ weight H W a t p Y * ((1/128:ℝ)^k * q^T.card) := by
  obtain ⟨hi,hl⟩ := mem_filter.mp he
  obtain ⟨hw,hx⟩ := mem_filter.mp hi
  have h := (mem_filter.mp hf).1
  obtain ⟨hW,hk'⟩ := active_size hr h
  obtain ⟨U,hus,hn,hy,hu,hg',hv,hd⟩ := maximal hp ht hr hx hf
  have he' : X ∪ U ∪ (F \ U) = X ∪ F := by rw [union_assoc,union_sdiff_of_subset hus]
  have hu₁ := card_sdiff_of_subset hus
  refine ⟨X ∪ U,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
    (union_subset (mem_powerset.mp hw) (hus.trans hW)),hy⟩,by linarith⟩,
    F \ U,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr hg',hu,by dsimp;omega⟩,?_⟩,?_,
      paid hp ht hq ha (by omega) hus (disjoint_of_subset_right hus (Fragments.apart h)) hv⟩
  · rw [he']; exact mem_powerset.mpr (finds hx h)
  · rw [union_sdiff_distrib,sdiff_eq_self_of_disjoint (Fragments.apart h),
      sdiff_eq_empty_iff_subset.mpr hus,union_empty]

theorem dispatch (hp : 0 < p) (ht : 0 ≤ t) (hq : 0 ≤ q) (ha : 262144*q ≤ a) (hk : k ≤ 2*s)
    (hr : ranked H W k) (z : ℝ) :
    ∑ X ∈ window H W t p z, weight H W a t p X * bill q (remain H (low H W X t p s) X) ≤
    ∑ Y ∈ window H W t p (z+4*k), ∑ u ∈ book H W Y t p (k-s),
      weight H W a t p Y * ((1/128:ℝ)^k * q^u.1.card) := by
  have ha' : 0 ≤ a := by linarith
  simp only [bill_sum,mul_sum]
  rw [sum_sigma',sum_sigma']
  apply pay_by_decoding _ _ _ _ (fun z => ⟨z.1 \ z.2.2,z.2.2⟩)
  · exact fun z _ => mul_nonneg (weight_nn ha' ht hp _ _ _) (by positivity)
  intro z hz
  obtain ⟨X,F⟩ := z
  obtain ⟨hh,hf⟩ := mem_sigma.mp hz
  obtain ⟨Y,hy,T,hu,he,hc⟩ := mail hp ht hq ha hk hr hh hf
  refine ⟨⟨Y,T,F⟩,mem_sigma.mpr ⟨hy,hu⟩,?_,hc⟩
  change (⟨Y \ F,F⟩ : (_ : Finset V) × Finset V) = ⟨X,F⟩
  rw [he]

end
end Flagship.Containers.Routing.Envelope
