import SpectrumEmbed

/-!
# Restricting an arbitrary ambient type to the sampled finite set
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

omit [DecidableEq V] in
theorem pullback (hr : ranked H W r) (hc : Costly H w T) (t : ℝ) :
    ∃ A : Graph ↥W, ranked A univ r ∧ Costly A (fun i => w i.val) T ∧
      survive H W w t = survive A univ (fun i => w i.val) t := by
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
  refine ⟨A,?_,?_,?_⟩
  · intro E h
    have h₁ := hr _ (mem_filter.mp h).2
    exact ⟨map_nonempty.mp h₁.1,subset_univ _,by simpa using h₁.2.2⟩
  · intro G hg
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
  have h₁ := rename_probability (w:=fun i => w i.val) e (z₀:=w)
    (fun _ => rfl) univ A t
  rwa [hA,he] at h₁

omit [DecidableEq V] in
theorem embed_all (hw : ∀ v, 0 ≤ w v) (hr : ranked H W r)
    (hc : Costly H w T) (ht : 0 < t) (hT : 0 < T) (strict : Bool) :
    survive H W w t ≤ worst r T t strict := by
  obtain ⟨A,hA,hc',he⟩ := pullback hr hc t
  rw [he]
  exact embed (fun i => hw i.val) hA hc' ht hT strict

end
end Flagship.Containers.Routing.Precision.Spectrum
