import ChainPin

/-!
# Recursive decomposition preserving the ground set for the probability law
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Shadow
variable {X Z : Finset V} {L : Finset V → Finset V → Prop}
variable {u z : Finset V × Finset V}

theorem Nested.cut (h : Nested H) (hh : Based H W) (hn : H.Nonempty) :
    ∃ v U A B, v ∈ U ∧ U ⊆ W ∧ H = A ∪ B ∧ A.Nonempty ∧
      (∀ F ∈ A, v ∈ F) ∧ Based A U ∧ Based B (W \ U) := by
  obtain ⟨E,he⟩ := hn
  obtain ⟨v,hv,hs⟩ := h.separate he (hh _ he).1
  let A := H.filter fun F => v ∈ F
  let B := H.filter fun F => v ∉ F
  let U := A.biUnion id
  have ha : E ∈ A := mem_filter.mpr ⟨he,hv⟩
  have hw : U ⊆ W := by
    intro w hm
    obtain ⟨F,hf,hv⟩ := mem_biUnion.mp hm
    exact (hh _ (mem_filter.mp hf).1).2 hv
  refine ⟨v,U,A,B,mem_biUnion.mpr ⟨E,ha,hv⟩,hw,?_,⟨E,ha⟩,fun F hf =>
    (mem_filter.mp hf).2,?_,?_⟩
  · ext F
    simp [A,B]
    tauto
  · intro F hf
    exact ⟨(hh _ (mem_filter.mp hf).1).1,fun w hm => mem_biUnion.mpr ⟨F,hf,hm⟩⟩
  intro F hf
  obtain ⟨hf,hf'⟩ := mem_filter.mp hf
  refine ⟨(hh _ hf).1,?_⟩
  intro w hm
  refine mem_sdiff.mpr ⟨(hh _ hf).2 hm,?_⟩
  intro hu
  obtain ⟨G,hg,hv⟩ := mem_biUnion.mp hu
  obtain ⟨hg,hg'⟩ := mem_filter.mp hg
  exact disjoint_left.mp (hs G hg hg' F hf hf') hv hm

theorem Nested.pays (h : Nested H) (hh : Based H W)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 < q) (hr : b*q ≤ chance a * chance b) :
    Pays H W q a b := by
  induction W using Finset.strongInductionOn generalizing H with
  | _ W ih =>
    rcases H.eq_empty_or_nonempty with he|hn
    · subst H
      refine ⟨∅,own_cover (by simp),?_⟩
      rw [bill_none,mul_zero]
      exact loss_positive_base hh ha
    obtain ⟨v,U,A,B,hv,hw,rfl,hn,hs,hA,hB⟩ := h.cut hh hn
    have hl := h.smaller (show A ⊆ A ∪ B from subset_union_left)
    have ht := h.smaller (show B ⊆ A ∪ B from subset_union_right)
    have hu : U.erase v ⊂ W :=
      (ssubset_iff_of_subset ((erase_subset v U).trans hw)).mpr
        ⟨v,hw hv,notMem_erase _ _⟩
    have hd : W \ U ⊂ W :=
      (ssubset_iff_of_subset sdiff_subset).mpr ⟨v,hw hv,fun hh => (mem_sdiff.mp hh).2 hv⟩
    have h₁ := root_price hv hs hn hA ha hb hq hr
      (fun he => ih _ hu (hl.chain.link hs) (link_base hA he))
    have h₂ := ih _ hd ht hB
    have hm := Pays.join ha hb hq.le disjoint_sdiff hA hB h₁ h₂
    rwa [union_sdiff_of_subset hw] at hm

end Shadow

end
end Flagship.Containers.Routing
