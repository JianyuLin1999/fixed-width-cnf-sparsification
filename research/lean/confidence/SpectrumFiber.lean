import SpectrumNear

/-!
# Lifting a single test through a map of finite ground sets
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

omit [DecidableEq I] in
theorem union_cost (hw : ∀ v, 0 < w v) (J : Finset I) (f : I → Graph V) :
    Fragments.price w (J.biUnion f) ≤ ∑ i ∈ J, Fragments.price w (f i) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [Fragments.price]
  | @insert i J hi ih =>
    have he : (insert i J).biUnion f = f i ∪ J.biUnion f := by ext; simp
    rw [he,sum_insert hi]
    exact (union_bill hw _ _).trans (add_le_add le_rfl ih)

def masses (W : Finset V) (w : V → ℝ) (cls : V → I) (i : I) :=
  ∑ v ∈ W with cls v = i, w v

theorem lifted (hw : ∀ v, 0 < w v) (W : Finset V) (cls : V → I) (D : Finset I) :
    ∃ G : Graph V, Fragments.price w G ≤ ∏ i ∈ D, masses W w cls i ∧
      (∀ F ∈ G, F.image cls = D) ∧
      ∀ E ⊆ W, D ⊆ E.image cls → ∃ F ∈ G, F ⊆ E := by
  induction D using Finset.induction_on with
  | empty => exact ⟨{∅},by simp [Fragments.price],by simp,fun _ _ _ => ⟨∅,by simp,empty_subset _⟩⟩
  | @insert i D hi ih =>
    obtain ⟨A,ha,he,hs⟩ := ih
    let R := W.filter fun v => cls v = i
    let f (v : V) := A.image (insert v)
    refine ⟨R.biUnion f,?_,?_,?_⟩
    · rw [prod_insert hi]
      refine (union_cost hw R f).trans ?_
      have hn : 0 ≤ masses W w cls i := sum_nonneg fun _ _ => (hw _).le
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ha hn)
      rw [masses,sum_mul]
      refine sum_le_sum fun u hu => ?_
      unfold f Fragments.price
      apply le_trans (sum_image_le_of_nonneg (fun _ _ => prod_nonneg (fun v _ => (hw v).le)))
      rw [mul_sum]
      refine le_of_eq (sum_congr rfl fun F hf => prod_insert ?_ )
      intro hv
      exact hi ((he F hf) ▸ mem_image.mpr ⟨u,hv,(mem_filter.mp hu).2⟩)
    · intro F hf
      obtain ⟨u,hu,hf'⟩ := mem_biUnion.mp hf
      obtain ⟨E,hE,rfl⟩ := mem_image.mp hf'
      rw [image_insert,he E hE,(mem_filter.mp hu).2]
    intro E hEW hD
    obtain ⟨h,h'⟩ := insert_subset_iff.mp hD
    obtain ⟨u,hu,hcls⟩ := mem_image.mp h
    obtain ⟨F,hf,hfe⟩ := hs E hEW h'
    exact ⟨insert u F,mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨hEW hu,hcls⟩,
      mem_image_of_mem _ hf⟩,insert_subset hu hfe⟩

end
end Flagship.Containers.Routing.Precision.Spectrum
