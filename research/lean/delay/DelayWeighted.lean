import DelayDrift

/-!
# The weighted availability inequality on an arbitrary finite support
-/
namespace Flagship.Containers.Routing.Delay
open Finset Function Fragments Real
open Profile Pivotal Precision Precision.Spectrum
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {w : V → ℝ} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z M T L u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

theorem weighted_drift (hw : ∀ v, 0 ≤ w v) (hr : ranked H W r)
    (hc : Costly H w T) (hs : Erasure.scale r ≤ s) :
    T*score W H w s ∅ ≤ drift W H w s := by
  let e : W ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let A := univ.filter fun F : Finset ↥W => F.map e ∈ H
  have he : univ.map e = W := by
    ext a
    constructor
    · intro ha
      obtain ⟨b,_,rfl⟩ := mem_map.mp ha
      exact b.property
    intro ha
    exact mem_map.mpr ⟨⟨a,ha⟩,mem_univ _,rfl⟩
  have hA : renamed e A = H := by
    ext E
    constructor
    · intro h
      obtain ⟨F,hf,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hf).2
    intro h
    have h₁ := (hr E h).2.1
    rw [←he] at h₁
    obtain ⟨F,_,rfl⟩ := subset_map_iff.mp h₁
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hr' : ranked A univ r := by
    intro E h
    have h₁ := hr _ (mem_filter.mp h).2
    exact ⟨map_nonempty.mp h₁.1,subset_univ _,by simpa using h₁.2.2⟩
  have hc' : Costly A (fun i => w i.val) T := by
    intro G hg
    have h₁ : Hits (renamed e G) H := by
      rw [←hA]
      constructor
      · intro E h
        obtain ⟨F,hf,rfl⟩ := mem_image.mp h
        obtain ⟨D,hd,hs⟩ := hg.1 F hf
        exact ⟨_,mem_image_of_mem _ hd,map_subset_map.mpr hs⟩
      intro E h
      obtain ⟨F,hf,rfl⟩ := mem_image.mp h
      exact map_nonempty.mpr (hg.2 F hf)
    have h₂ := hc _ h₁
    rw [Fragments.price,renamed,sum_image (map_injective e).injOn] at h₂
    simp only [prod_map] at h₂
    exact h₂
  have hv := finite_drift (fun i => hw i.val) hr' hc' hs
  have hx := map_score (w:=fun i => w i.val) e (u:=w) (fun _ => rfl) univ A s ∅
  have hy := map_drift (w:=fun i => w i.val) e (u:=w) (fun _ => rfl) univ A s
  rw [he,hA,map_empty] at hx
  rw [he,hA] at hy
  rwa [hx,hy]

theorem weighted_static (hw : ∀ v, 0 ≤ w v) (hr : ranked H W r)
    (hc : Costly H w T) (hs : Erasure.scale r ≤ s) (ha : 0 < survive H W w s) :
    T ≤ ∑ i ∈ W, w i * (1 -
      (mean W w s (fun Y => okay H (insert i Y))/survive H W w s)^96) := by
  have he := weighted_drift hw hr hc hs
  rw [score_zero] at he
  apply le_of_mul_le_mul_right _ (pow_pos ha 96)
  apply he.trans
  rw [drift,sum_mul]
  apply le_of_eq
  refine sum_congr rfl fun i _ => ?_
  rw [score_zero,mul_assoc,sub_mul,one_mul,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ ha.ne')]
  simp [score]

end
end Flagship.Containers.Routing.Delay
