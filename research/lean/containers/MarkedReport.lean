import MarkedSwap

/-!
# Encoding a delayed obstruction with one blocked vertex and a release set
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


variable {h s m j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {P T J : Finset V}


def probes (H : Graph V) (Y : Finset V) (v : V) (j : ℕ) :=
  (found H (insert v Y)).powersetCard j

theorem Swap.probe (hc : Swap H W X F C s k) (hl : k-s ≤ s) (hv : v ∈ F \ C) :
    ∃ P ∈ probes H (X ∪ C) v (k-s), P ⊆ C := by
  obtain ⟨he,hy⟩ := mem_filter.mp (obstructed (hc.out hv))
  obtain ⟨P,hp⟩ := powersetCard_nonempty.mpr (hl.trans (hc.many hv he hy))
  obtain ⟨hm,hc⟩ := mem_powersetCard.mp hp
  exact ⟨P,mem_powersetCard.mpr ⟨hm.trans inter_subset_right,hc⟩,hm.trans inter_subset_left⟩

theorem Swap.restore (hc : Swap H W X F C s k) : (X ∪ C) \ F = X := by
  rw [union_sdiff_distrib,sdiff_eq_self_of_disjoint hc.apart,
    sdiff_eq_empty_iff_subset.mpr hc.part, union_empty]

theorem Swap.report (hc : Swap H W X F C s k) (hl : k-s ≤ s)
    (ha : A ⊆ H) (hx : Legal H X) (hf : F ∈ live A X) :
    ∃ v ∈ blocked H W (X ∪ C), ∃ P ∈ probes H (X ∪ C) v (k-s),
    ∃ T ∈ (freed H W (X ∪ C) P).powerset,
      F ∈ (found A ((X ∪ C) ∪ insert v T)).powerset ∧
      X ⊆ (X ∪ C) \ P ∧ F.card = C.card + (T.card+1) := by
  obtain ⟨v,hv⟩ := hc.left
  obtain ⟨P,hp,hP⟩ := hc.probe hl hv
  have ht := hc.released hP (mem_powersetCard.mp hp).2
  refine ⟨v,hc.out hv,P,hp,(F \ C).erase v,
    mem_powerset.mpr ((erase_subset _ _).trans ht),?_,hc.partial hP,?_⟩
  · rw [insert_erase hv,union_assoc,union_sdiff_of_subset hc.part]
    exact mem_powerset.mpr (finds (fun E he => hx E (ha he)) hf)
  · rw [card_erase_of_mem hv,card_sdiff_of_subset hc.part]
    have hu := card_pos.mpr hc.left
    rw [card_sdiff_of_subset hc.part] at hu
    omega

theorem pay_by_decoding {ι ω : Type*} (I : Finset ι) (O : Finset ω)
    (f : ι → ℝ) (g : ω → ℝ) (dec : ω → ι)
    (hg : ∀ o ∈ O, 0 ≤ g o)
    (h : ∀ i ∈ I, ∃ o ∈ O, dec o = i ∧ f i ≤ g o) :
    ∑ i ∈ I, f i ≤ ∑ o ∈ O, g o := by
  classical
  calc
    _ ≤ ∑ i ∈ I, ∑ o ∈ O, if dec o = i then g o else 0 := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨o,ho,he,hu⟩ := h i hi
      refine hu.trans ?_
      rw [← sum_filter]
      exact single_le_sum (fun x hx => hg _ (mem_filter.mp hx).1) (mem_filter.mpr ⟨ho,he⟩)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro o ho
      simp only [sum_ite_eq]
      split <;> first | exact le_rfl | exact hg _ ho

end
end Flagship.Containers.Routing
