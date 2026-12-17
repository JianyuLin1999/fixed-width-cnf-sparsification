import HeredityMaximal

/-!
# Recording a variable-length remainder and decoding from the original edge
-/
namespace Flagship.Containers.Routing.Sprinkle.Heredity
open Finset Function Fragments Reach Universality.Pivot
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S E F U T : Finset V}
variable {q p K x y t a δ b u c z M R : ℝ} {m k n r i h s l j d : ℕ}


def records (H : Graph V) (W Y : Finset V) (t : ℝ) (m : ℕ) :=
  (range m).sigma fun i => (powersetCard (i+1) (gate H W Y t)).sigma fun T =>
    (found H (Y ∪ T)).powerset

def below (H : Graph V) (W : Finset V) (t M : ℝ) :=
  (inputs H W).filter fun X => D H W t X ≤ M

theorem mail (ht : 0 ≤ t) (hj : 4 ≤ j) (hq : 0 ≤ q) (ha : 512*q ≤ a)
    (hk : 2 ≤ k) (hm : k-s = drops k j) (hr : ranked H W k)
    (he : X ∈ below H W t M) (hf : F ∈ remain H (rare H W X t (cutoff j) s) X) :
    ∃ Y ∈ below H W t (M+4*k*j), ∃ i T,
      (⟨i,T,F⟩ : (_ : ℕ) × (_ : Finset V) × Finset V) ∈ records H W Y t (k-s) ∧
      Y \ F = X ∧ mass H W a t j X * q^F.card ≤
        mass H W a t j Y * ((1/16:ℝ)^k * q^(i+1)) := by
  obtain ⟨hi,hl⟩ := mem_filter.mp he
  obtain ⟨hw,hx⟩ := mem_filter.mp hi
  have h := (mem_filter.mp hf).1
  obtain ⟨hW,hk'⟩ := active_size hr h
  obtain ⟨U,hus,hn,hs,hv,hy,hu,hg,hd⟩ := maximal_part ht hj hk hr hx hm hf
  have he' : X ∪ U ∪ (F \ U) = X ∪ F := by rw [union_assoc,union_sdiff_of_subset hus]
  have hu' := card_pos.mpr hu
  have hu₁ := card_sdiff_of_subset hus
  refine ⟨X ∪ U,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
    (union_subset (mem_powerset.mp hw) (hus.trans hW)),hy⟩,by linarith⟩,
    (F \ U).card - 1,F \ U,mem_sigma.mpr ⟨mem_range.mpr (by dsimp; omega),
      mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨hg,by dsimp;omega⟩,?_⟩⟩,?_,
      pay_move ht hj hq ha (disjoint_of_subset_right hus (apart h)) hn (by omega) hv⟩
  · rw [he']; exact mem_powerset.mpr (finds hx h)
  · rw [union_sdiff_distrib,sdiff_eq_self_of_disjoint (apart h),
      sdiff_eq_empty_iff_subset.mpr hus,union_empty]

theorem dispatch (ht : 0 ≤ t) (hj : 4 ≤ j) (hq : 0 ≤ q) (ha : 512*q ≤ a)
    (hk : 2 ≤ k) (hm : k-s = drops k j) (hr : ranked H W k) (M : ℝ) :
    ∑ X ∈ below H W t M, mass H W a t j X * bill q (remain H (rare H W X t (cutoff j) s) X) ≤
    ∑ Y ∈ below H W t (M+4*k*j), ∑ u ∈ records H W Y t (k-s),
      mass H W a t j Y * ((1/16:ℝ)^k * q^(u.1+1)) := by
  simp only [bill_sum,mul_sum]
  rw [sum_sigma',sum_sigma']
  apply pay_by_decoding _ _ _ _ (fun z => ⟨z.1 \ z.2.2.2,z.2.2.2⟩)
  · exact fun z _ => mul_nonneg (mass_nn (le_trans (by positivity) ha) ht _ _ _ _) (by positivity)
  intro z hz
  obtain ⟨X,F⟩ := z
  obtain ⟨hh,hf⟩ := mem_sigma.mp hz
  obtain ⟨Y,hy,i,T,hu,he,hc⟩ := mail ht hj hq ha hk hm hr hh hf
  refine ⟨⟨Y,i,T,F⟩,mem_sigma.mpr ⟨hy,hu⟩,?_,hc⟩
  change (⟨Y \ F,F⟩ : (_ : Finset V) × Finset V) = ⟨X,F⟩
  rw [he]

end
end Flagship.Containers.Routing.Sprinkle.Heredity
