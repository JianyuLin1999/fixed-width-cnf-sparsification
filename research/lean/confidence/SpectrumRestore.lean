import SpectrumScale

/-!
# Restoring the common hypergraph covered by every augmented vertex set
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

variable {f g : I → Finset V} {J : I → Graph V} {e : I → ℝ}

omit [DecidableEq I] in
theorem common_graph [Fintype I] (hw : ∀ v, 0 < w v) (hr : ranked H W r) (hc : Costly H w T)
    (hh : ∀ i, Hits (J i) (outside H (f i))) :
    ∃ K, ranked K W r ∧ Costly K w (T - ∑ i, Fragments.price w (J i)) ∧
      ∀ i, Hits (singles (f i)) K := by
  let K := H.filter (fun E => ∀ i, ¬ Disjoint E (f i))
  refine ⟨K,fun E he => hr E (mem_filter.mp he).1,?_,?_⟩
  · intro G hg
    have hj : Hits (G ∪ univ.biUnion J) H := by
      constructor
      · intro E he
        by_cases h : ∀ i, ¬ Disjoint E (f i)
        · obtain ⟨D,hd,hD⟩ := hg.1 E (mem_filter.mpr ⟨he,h⟩)
          exact ⟨D,mem_union_left _ hd,hD⟩
        push Not at h
        obtain ⟨i,hi⟩ := h
        obtain ⟨D,hd,hD⟩ := (hh i).1 E (mem_filter.mpr ⟨he,hi⟩)
        exact ⟨D,mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,hd⟩),hD⟩
      intro F hf
      rcases mem_union.mp hf with h|h
      · exact hg.2 _ h
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
      exact (hh i).2 F hi
    linarith only [hc _ hj,union_bill hw G (univ.biUnion J),union_cost hw univ J]
  intro i
  exact touches.mpr fun E he => not_disjoint_iff.mp ((mem_filter.mp he).2 i)

omit [DecidableEq I] in
theorem reserve_gap (hw : ∀ v, 0 < w v) (hb : 1 ≤ b)
    (hf : ∀ i, Reserve H W w T b (g i) (f i) (J i) (e i))
    (hn : ∀ i, T-δ ≤ mass w (g i)) (he : ∀ i, e i ≤ δ)
    (hs : ∀ i j, i ≠ j → 1/2-2*δ ≤ mass w (g i \ g j))
    (hd : δ ≤ 1/16) (i j : I) (hij : i ≠ j) :
    1/4 ≤ mass w (f i \ f j) := by
  have h : g i \ g j ⊆ (f i \ f j) ∪ (f j \ g j) := by
    intro v hv
    obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
    by_cases h : v ∈ f j
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h,hv'⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨(hf i).sub hv,h⟩)
  have hm := mass_split (f j) (g j) w
  rw [inter_eq_right.mpr (hf j).sub] at hm
  have hu := (mass_mono hw h).trans (mass_union hw _ _)
  linarith only [hu,hm,(hf j).limit hw hb,hn j,he j,hs i j hij,hd]

theorem near_pure (hb : B ⊆ W) (hl : T-δ ≤ mass w B) (hu : mass w B ≤ T+δ)
    (hh : Hits (singles B) H) (hd : 0 ≤ δ) : Near H W w T δ B := by
  refine ⟨hb,hl,hu,∅,⟨?_,by simp⟩,by simpa [Fragments.price] using (show 0 ≤ 2*δ by positivity)⟩
  intro E he
  obtain ⟨he,h⟩ := mem_filter.mp he
  exact (not_disjoint_iff.mpr (touches.mp hh E he) h).elim

end
end Flagship.Containers.Routing.Precision.Spectrum
