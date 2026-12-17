import DenseExposed

/-!
# A packing bound within a row in which distinct edges never meet at a single point
-/
namespace Flagship.Containers.Routing.Cross.Dense
open Finset Function Fragments Shadow
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {H A C : Graph V} {S W E F U Z G D : Finset V} {u v : V}
variable {k m i l r t n d : ℕ} {q p a b : ℝ}


def NoOne (A : Graph V) := ∀ E ∈ A, ∀ F ∈ A, ¬ Disjoint E F → 1 < (E ∩ F).card

theorem anchor (ha : ChainOnEdges A) (hp : NoOne A) (he : E ∈ A) (hn : E.Nonempty) :
    ∃ P ⊆ E, P.card = 2 ∧ ∀ F ∈ A, ¬ Disjoint E F → P ⊆ F := by
  let D := A.filter fun F => ¬ Disjoint E F
  have he' : E ∈ D := mem_filter.mpr ⟨he,fun h =>
    hn.ne_empty (by simpa using disjoint_iff_inter_eq_empty.mp h)⟩
  obtain ⟨F,hf,hm⟩ := exists_min_image D (fun F => (E ∩ F).card) ⟨E,he'⟩
  obtain ⟨hf,hd⟩ := mem_filter.mp hf
  obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp (hp E he F hf hd)
  have hP : ({u,v} : Finset V) ⊆ E ∩ F := insert_subset hu (singleton_subset_iff.mpr hv)
  refine ⟨_,hP.trans inter_subset_left,card_pair hne,?_⟩
  intro G hg hg'
  have hsub : E ∩ F ⊆ E ∩ G := by
    rcases ha E he F hf G hg (hp E he F hf hd) (hp E he G hg hg') with h|h
    · exact h
    · exact (eq_of_subset_of_card_le h (hm G (mem_filter.mpr ⟨hg,hg'⟩))).symm.subset
  exact hP.trans (hsub.trans inter_subset_right)

theorem pairs (hr : 0 < r) (ha : ChainOnEdges A) (hp : NoOne A)
    (hb : ∀ E ∈ A, E ⊆ W ∧ r ≤ E.card) :
    ∃ C, Covers C A ∧ (∀ P ∈ C, P.card = 2) ∧ r*C.card ≤ W.card := by
  induction A using Finset.strongInductionOn generalizing W with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with h|⟨E,he⟩
    · subst A; exact ⟨∅,own_cover (by simp),by simp,by simp⟩
    obtain ⟨hw,he'⟩ := hb E he
    have hn := card_pos.mp (hr.trans_le he')
    obtain ⟨P,hs,h2,hc⟩ := anchor ha hp he hn
    let J := A.filter (Disjoint E)
    have hj : J ⊆ A := filter_subset ..
    have hj' : J ⊂ A := by
      rw [ssubset_iff_of_subset hj]
      exact ⟨E,he,fun hf => hn.ne_empty
        (by simpa using disjoint_iff_inter_eq_empty.mp (mem_filter.mp hf).2)⟩
    have hn' : NoOne J := fun E he F hf => hp E (hj he) F (hj hf)
    have ht : ∀ F ∈ J, F ⊆ W \ E ∧ r ≤ F.card := by
      intro F hf
      obtain ⟨hw',hc'⟩ := hb F (hj hf)
      refine ⟨?_,hc'⟩
      intro v hv
      exact mem_sdiff.mpr ⟨hw' hv,fun hv' => disjoint_left.mp (mem_filter.mp hf).2 hv' hv⟩
    obtain ⟨C,hC,hp',hle⟩ := ih J hj' (ha.smaller hj) hn' ht
    refine ⟨insert P C,⟨?_,?_⟩,?_,?_⟩
    · intro F hf
      by_cases hd : Disjoint E F
      · obtain ⟨T,ht',he''⟩ := hC.1 F (mem_filter.mpr ⟨hf,hd⟩)
        exact ⟨T,mem_insert_of_mem ht',he''⟩
      · exact ⟨P,mem_insert_self _ _,hc F hf hd⟩
    · intro S hS
      rcases mem_insert.mp hS with h|h
      · exact ⟨card_pos.mp (by rw [h,h2]; decide),E,he,by rwa [h]⟩
      · obtain ⟨hn,F,hf,hs⟩ := hC.2 S h
        exact ⟨hn,F,hj hf,hs⟩
    · intro S hS
      rcases mem_insert.mp hS with h|h
      · rw [h,h2]
      · exact hp' S h
    · apply (Nat.mul_le_mul_left r (card_insert_le P C)).trans
      rw [Nat.mul_succ,←card_sdiff_add_card_eq_card hw]
      exact Nat.add_le_add hle he'

end
end Flagship.Containers.Routing.Cross.Dense
