import RootStep

/-!
# Sharp bound by rank, including nonuniform families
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

theorem nested_rate (h : Nested H) (hr : ranked H W (n+1))
    (ha : 0 ≤ a) (hq : 0 < q) :
    Pays H W q a (sequence a q n) := by
  induction W using Finset.strongInductionOn generalizing H n with
  | _ W ih =>
    rcases H.eq_empty_or_nonempty with he|hn
    · subst H
      refine ⟨∅,own_cover (by simp),?_⟩
      rw [bill_none,mul_zero]
      exact loss_positive_base hr.base ha
    obtain ⟨v,U,A,B,hv,hw,rfl,hn,hs,hA,hB⟩ := h.cut hr.base hn
    have hl := h.smaller (show A ⊆ A ∪ B from subset_union_left)
    have ht := h.smaller (show B ⊆ A ∪ B from subset_union_right)
    have hu : U.erase v ⊂ W :=
      (ssubset_iff_of_subset ((erase_subset v U).trans hw)).mpr
        ⟨v,hw hv,notMem_erase _ _⟩
    have hd : W \ U ⊂ W :=
      (ssubset_iff_of_subset sdiff_subset).mpr ⟨v,hw hv,fun hh => (mem_sdiff.mp hh).2 hv⟩
    have hrA : ranked A U (n+1) :=
      fun E he => ⟨(hA E he).1,(hA E he).2,(hr E (mem_union_left _ he)).2.2⟩
    have hrB : ranked B (W \ U) (n+1) :=
      fun E he => ⟨(hB E he).1,(hB E he).2,(hr E (mem_union_right _ he)).2.2⟩
    have h₁ : Pays A U q a (sequence a q n) := by
      refine exact_root hv hs hn hrA ha hq ?_
      intro l hnl he
      apply ih _ hu (hl.chain.link hs)
      intro F hf
      refine ⟨(link_base hA he F hf).1,(link_base hA he F hf).2,?_⟩
      obtain ⟨E,hE,rfl⟩ := mem_image.mp hf
      rw [card_erase_of_mem (hs E hE)]
      have ho := (hrA E hE).2.2
      omega
    have h₂ := ih _ hd ht hrB
    have hm := Pays.join ha (seq_nonneg ha hq _) hq.le disjoint_sdiff hA hB h₁ h₂
    rwa [union_sdiff_of_subset hw] at hm

theorem nested_loss (h : Nested H) (hr : ranked H W (n+1))
    (ha : 0 ≤ a) (hq : 0 < q) (hy : Heavy q y H) :
    sequence a q n * y ≤ loss (odds a) H W := by
  obtain ⟨G,hg,hc⟩ := nested_rate h hr ha hq
  exact (mul_le_mul_of_nonneg_left (hy _ hg) (seq_nonneg ha hq _)).trans hc

end Shadow

end
end Flagship.Containers.Routing
