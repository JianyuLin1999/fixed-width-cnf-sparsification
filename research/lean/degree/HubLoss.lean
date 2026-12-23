import HubPrice

/-!
# Adding one mandatory omission costs at most its intensity
-/
namespace Flagship.Containers.Routing.Hub
open Finset Function Fragments
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [DecidableEq V] {H A G : Graph V} {W U E S T B : Finset V}
variable {m r l : ℕ} {a q c x κ : ℝ}

theorem smaller (ha : 0 ≤ a) (hw : W ⊆ U) (hh : Based H W) (hb : Based A U)
    (he : ∀ E ∈ A, ∃ F ∈ H, F ⊆ E) :
    loss (odds a) A U ≤ loss (odds a) H W := by
  obtain ⟨hp,hl⟩ := log_okay (fun _ h => (hh _ h).1) ha W
  obtain ⟨_,hu⟩ := log_okay (fun _ h => (hb _ h).1) ha U
  have hs : law W a (okay H) ≤ law U a (okay A) := by
    rw [←coin_intensity,←Degree.pad hh hw,coin_intensity]
    refine law_mono ha fun X _ => ?_
    by_cases h : Legal H X
    · have h₁ : Legal A X := by
        intro E hE hs
        obtain ⟨F,hF,h₂⟩ := he E hE
        exact h F hF (h₂.trans hs)
      simp [okay,h,h₁]
    rw [okay,if_neg h,okay]
    split <;> norm_num
  have h := Real.log_le_log hp hs
  rwa [hl,hu,neg_le_neg_iff] at h

theorem loss_one (z : V) (ha : 0 ≤ a) :
    loss (odds a) {{z}} {z} = a := by
  have h := sure_edge (Subset.rfl (s:=({z} : Finset V))) a
  have h₁ := (log_okay (H:={{z}}) (by simp) ha {z}).2
  rw [hit,card_singleton,pow_one,chance] at h
  rw [show law {z} a (okay {{z}}) = Real.exp (-a) by linarith,Real.log_exp] at h₁
  exact (neg_inj.mp h₁).symm

theorem hub_loss {z : V} (ha : 0 ≤ a) (hw : W ⊆ U) (hz : z ∈ U) (hn : z ∉ W)
    (hh : Based H W) (hb : Based A U) (he : ∀ E ∈ A, E ∈ H ∨ z ∈ E) :
    loss (odds a) A U ≤ loss (odds a) H W + a := by
  have hd : Disjoint W {z} := disjoint_singleton_right.mpr hn
  have hg : Based {{z}} {z} := by simp [Based]
  have hf : Based (H ∪ {{z}}) (W ∪ {z}) := by
    intro E hE
    rcases mem_union.mp hE with h|h
    · exact ⟨(hh E h).1,(hh E h).2.trans subset_union_left⟩
    exact ⟨(hg E h).1,(hg E h).2.trans subset_union_right⟩
  refine (smaller ha (union_subset hw (singleton_subset_iff.mpr hz)) hf hb ?_).trans_eq ?_
  · intro E hE
    rcases he E hE with h|h
    · exact ⟨E,mem_union_left _ h,Subset.rfl⟩
    exact ⟨{z},mem_union_right _ (mem_singleton_self _),singleton_subset_iff.mpr h⟩
  rw [loss_add hh hd hg (odds_nonneg ha),loss_one z ha]

end
end Flagship.Containers.Routing.Hub
