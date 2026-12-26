import SplitQuarterBase

/-!
# No four separated labels at cost nine quarters
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T : ℝ}
variable {m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j k l o : I}

theorem Family.pair_force (h : Family W w f T) (g : OnGrid w 4)
    (hs : Separated w f J) (hu : left W w f T J ≤ 2+1/4)
    (hi : i ∈ J) (hj : j ∈ J) (hk : k ∈ J) (hf : f i ⊆ W)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    RowAt f J {j,k} := by
  by_cases h₀ : (f i \ f j) ⊆ f k
  · have hh : mass w (f i \ f j) ≤ extra W w f J {i,k} := by
      apply h.mono
      intro v hv
      have hh := (mem_sdiff.mp hv).1
      refine mem_sdiff.mpr ⟨mem_core.mpr ⟨hf hh,?_⟩,fun he =>
        (mem_sdiff.mp hv).2 (core_in hj he)⟩
      intro u hu
      rcases mem_insert.mp hu with rfl|he
      · exact hh
      rw [mem_singleton.mp he]
      exact h₀ hv
    linarith [h.pair_cap g hs hi hk hik,hs _ hi _ hj hij]
  obtain ⟨v,hv,hvk⟩ := not_subset.mp h₀
  obtain ⟨hvi,hvj⟩ := mem_sdiff.mp hv
  exact h.pair_presence (by linarith) hi hj hk hjk hvi hvj hvk

theorem Family.four_charge (h : Family W w f T) (g : OnGrid w 4)
    (hs : Separated w f J) (hu : left W w f T J ≤ 2+1/4)
    (hf : ∀ i ∈ J, f i ⊆ W)
    (hi : i ∈ J) (hj : j ∈ J) (hk : k ∈ J) (hl : l ∈ J)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    1 ≤ mass w ((f i \ f j) \ f k) := by
  have hr := h.pair_force g hs hu hj hi hl (hf j hj) hij.symm hjl hil
  have he := h.pair_common g hs (by linarith) hr hil hi hj hk hij hik hjk
    (by simp [hij.symm,hjl]) (by simp [hik.symm,hkl])
  linarith

theorem Family.quarter_four (h : Family W w f T) (g : OnGrid w 4)
    (hs : Separated w f J) (hu : left W w f T J ≤ 2+1/4)
    (hf : ∀ i ∈ J, f i ⊆ W) : J.card ≤ 3 := by
  by_contra! hc
  have ht : left W w f T J < 3 := by linarith
  obtain ⟨i,hi,j,hj,hij,hp⟩ := h.some_pair ht hc
  obtain ⟨k,hk,l,hl,hki,hkj,hli,hlj,hkl⟩ := pair_fresh hi hj hij hc
  have ha := h.four_charge g hs hu hf hi hj hk hl hij hki.symm hli.symm
    hkj.symm hlj.symm hkl
  have hb := h.four_charge g hs hu hf hi hj hl hk hij hli.symm hki.symm
    hlj.symm hkj.symm hkl.symm
  have hd := h.pair_disjoint ht hi hj hk hl hkj.symm hlj hkl.symm
  have he : mass w ((f i \ f j) \ f k) + mass w ((f i \ f j) \ f l) ≤
      mass w (f i \ f j) := by
    unfold mass
    rw [←sum_union hd]
    exact h.mono (union_subset sdiff_subset sdiff_subset)
  linarith [h.pair_difference hp]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
