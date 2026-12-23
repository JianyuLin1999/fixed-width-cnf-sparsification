import ShallowCount

/-!
# Exponential growth of shallow traces with an explicit constant
-/
namespace Flagship.Containers.Routing.Traces
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G : Graph V} {W X C U E F S T Z : Finset V} {v : V}
variable {q p x y t a b c w D δ : ℝ} {m d k n i j : ℕ}


theorem remove_point (H : Graph V) (C : Finset V) (k : ℕ) (v : V) :
    layer H C (k+1) ⊆ layer H (C.erase v) (k+1) ∪
      ((neighbors (pairs H C k) v).powersetCard k).image (insert v) := by
  intro T ht
  by_cases hv : v ∈ T
  · exact mem_union_right _ (mem_image.mpr ⟨_,near ht hv,insert_erase hv⟩)
  obtain ⟨hm,hc⟩ := mem_filter.mp ht
  obtain ⟨hn,E,he,rfl⟩ := mem_view.mp hm
  refine mem_union_left _ (mem_filter.mpr ⟨mem_view.mpr ⟨hn,E,he,?_⟩,hc⟩)
  ext u
  simp only [mem_inter,mem_erase]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h =>
    ⟨h.1,fun heq => hv (heq ▸ mem_inter.mpr h),h.2⟩⟩

theorem total (hg : LinearPairs H d) (hd : 0 < d) (he : E ∈ H) (hs : C ⊆ E)
    (hk : 0 < k) :
    (layer H C (k+1)).card ≤ C.card*(24*d)^k := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    rcases C.eq_empty_or_nonempty with rfl | hn
    · simp [layer,view]
      exact fun _ h _ _ he => (h he.symm).elim
    obtain ⟨v,hv,hm⟩ := low hg he hs hk hn
    have ht := ih _ (erase_ssubset hv) ((erase_subset _ _).trans hs)
    have hu := card_le_card (remove_point H C k v)
    refine (hu.trans (card_union_le _ _)).trans
      ((Nat.add_le_add ht (card_image_le.trans (choose_cap hd hm))).trans ?_)
    rw [←Nat.succ_mul,card_erase_of_mem hv,Nat.succ_eq_add_one,Nat.sub_add_cancel (card_pos.mpr hn)]

theorem expansion (hg : LinearPairs H d) (hd : 0 < d) : Growth H (24*d) := by
  intro E he C hs k
  rcases k.eq_zero_or_pos with rfl | hp
  · have hm : layer H C 1 ⊆ C.powersetCard 1 := by
      intro T ht
      obtain ⟨h,h'⟩ := mem_filter.mp ht
      exact mem_powersetCard.mpr ⟨inside h,h'⟩
    have h := card_le_card hm
    rw [card_powersetCard,Nat.choose_one_right] at h
    rw [pow_zero,mul_one]
    exact_mod_cast h
  exact_mod_cast total hg hd he hs hp

end
end Flagship.Containers.Routing.Traces
