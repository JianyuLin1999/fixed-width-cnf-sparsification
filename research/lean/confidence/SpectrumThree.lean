import SpectrumLink

/-!
# Three distinct optimal graph covers need two units beyond their common part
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

theorem three (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (hb : Pure H W w T B) (hd : Pure H W w T D) (hf : Pure H W w T F)
    (hbd : B ≠ D) (hbf : B ≠ F) (hdf : D ≠ F)
    (hsb : S ⊆ B) (hsd : S ⊆ D) (hsf : S ⊆ F) :
    2 + (∑ v ∈ S, w v) ≤ T := by
  by_cases h : B ⊆ D ∪ F
  · have h₁ : Disjoint (B \ D) (B \ F) := by
      rw [disjoint_left]
      intro v hv hv'
      rcases mem_union.mp (h (mem_sdiff.mp hv).1) with h|h
      · exact (mem_sdiff.mp hv).2 h
      exact (mem_sdiff.mp hv').2 h
    have h₂ := disjoint_charge hw h₁ (sdiff_subset_sdiff Subset.rfl hsd)
      (sdiff_subset_sdiff Subset.rfl hsf)
    linarith [hb.distance hd hc hw hbd,hb.distance hf hc hw hbf,
      sum_sdiff (f:=w) hsb,hb.2.1]
  obtain ⟨v,hv,hv'⟩ := not_subset.mp h
  have hd' : v ∉ D := fun h => hv' (mem_union_left _ h)
  have hf' : v ∉ F := fun h => hv' (mem_union_right _ h)
  have h₁ : 1 ≤ ∑ u ∈ (D ∩ F) \ B, w u := by
    refine graph_link hw hr hc hb hv hd hd' ?_
    exact fun _ _ hn ha => mem_sdiff.mpr
      ⟨mem_inter.mpr ⟨ha D hd hd',ha F hf hf'⟩,hn⟩
  have h₂ : Disjoint ((D ∩ F) \ B) (D \ F) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2
      (mem_inter.mp (mem_sdiff.mp h).1).2
  have h₃ := disjoint_charge hw h₂ (sdiff_subset_sdiff inter_subset_left hsb)
    (sdiff_subset_sdiff Subset.rfl hsf)
  linarith [hd.distance hf hc hw hdf,sum_sdiff (f:=w) hsd,hd.2.1]

theorem three_price (h : Feasible 2 T 3) : 2 ≤ T := by
  obtain ⟨W,H,w,f,hw,hr,hc,hi,hp⟩ := one_system h
  simpa using three hw hr hc (hp 0) (hp 1) (hp 2)
    (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide))
    (empty_subset _) (empty_subset _) (empty_subset _)

theorem at_most_two (hT : 0 ≤ T) (ht : T < 2) : index 2 T ≤ 2 := by
  by_contra! hn
  exact ht.not_ge (three_price ((criterion (by decide) hT (n:=2)).mp hn))

end
end Flagship.Containers.Routing.Precision.Spectrum
