import BarrierCut

/-!
# Two blocks and the obstruction family
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}

def family (W D : Finset V) (k s : ℕ) : Graph V :=
  W.powersetCard k ∪ (W.powersetCard (s+1)).biUnion
    (fun E => D.image fun v => insert v E)

theorem central {X : Finset V} (h : X ∈ W.powersetCard k) (D : Finset V) (s : ℕ) :
    X ∈ family W D k s := mem_union_left _ h

theorem level_legal : Legal (W.powersetCard k) X ↔ (X ∩ W).card < k := by
  constructor
  · intro hl
    by_contra! h
    obtain ⟨E,he⟩ := powersetCard_nonempty.mpr h
    obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp he
    exact hl E (mem_powersetCard.mpr ⟨h₁.trans inter_subset_right,h₂⟩)
      (h₁.trans inter_subset_left)
  · intro hl F hf hF
    obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hf
    have := card_le_card (subset_inter hF h₁)
    omega

theorem clear : Legal (family W D k s) X ↔
    (X ∩ W).card < k ∧ ((X ∩ W).card ≤ s ∨ Disjoint X D) := by
  constructor
  · intro hl
    refine ⟨level_legal.mp (fun E he => hl E (central he _ _)),?_⟩
    by_cases ht : (X ∩ W).card ≤ s
    · exact .inl ht
    right
    rw [disjoint_left]
    intro v hv hd
    obtain ⟨E,he⟩ := powersetCard_nonempty.mpr (show s+1 ≤ (X ∩ W).card by omega)
    obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp he
    exact hl (insert v E) (mem_union_right _ (mem_biUnion.mpr ⟨E,mem_powersetCard.mpr
      ⟨h₁.trans inter_subset_right,h₂⟩,mem_image.mpr ⟨v,hd,rfl⟩⟩))
      (insert_subset hv (h₁.trans inter_subset_left))
  · rintro ⟨hk,h⟩ F hf hF
    rcases mem_union.mp hf with hh|hh
    · exact level_legal.mpr hk F hh hF
    obtain ⟨E,he,hh⟩ := mem_biUnion.mp hh
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hh
    obtain ⟨h₁,h₂⟩ := insert_subset_iff.mp hF
    rcases h with hx|hx
    · exact level_legal.mpr (Nat.lt_succ_of_le hx) E he h₂
    · exact disjoint_left.mp hx h₁ hv

theorem rank (hs : s+2 ≤ k) (W D : Finset V) :
    ranked (family W D k s) (W ∪ D) k := by
  intro E he
  rcases mem_union.mp he with h|h
  · obtain ⟨he,hc⟩ := mem_powersetCard.mp h
    exact ⟨card_pos.mp (by omega),he.trans subset_union_left,hc.le⟩
  obtain ⟨F,hF,hh⟩ := mem_biUnion.mp h
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hh
  obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hF
  exact ⟨insert_nonempty _ _,insert_subset (mem_union_right _ hv)
    (h₁.trans subset_union_left),(card_insert_le _ _).trans (by omega)⟩

end
end Flagship.Containers.Routing.RatioBound.Barrier
