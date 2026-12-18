import CorePins

/-!
# An unconditional instance of the link criterion
-/
namespace Flagship.Containers.Routing.Regular
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R d₀ : ℝ} {m k n r i h s l j d : ℕ} {v : V}
variable {α β γ c₀ θ B₀ : ℝ}
open RatioBound

theorem pair_sites (hi : Interior K W p t) (hp : 0 < p)
    (hv : 2 * blockedProb K W t v < 1)
    (ha : A ⊆ trim K) (hr : ranked A W 2) (hs : ∀ E ∈ A, v ∈ E) :
    ∀ F ∈ spokes A v, ∃ u ∈ newBlocks K W {v}, F = {u} := by
  intro F hf
  obtain ⟨hL,hN⟩ := star_trials ha hs F hf
  have hs₁ : F ⊆ W ∧ F.card = 1 := by
    obtain ⟨E,he,rfl⟩ := mem_image.mp hf
    have h₀ : (E.erase v).Nonempty := nonempty_iff_ne_empty.mpr fun he' => by
      rw [he'] at hN
      exact hN (hi.active hp hv)
    have h₁ := card_pos.mpr h₀
    have h₂ := (hr E he).2.2
    have h₃ := card_erase_of_mem (hs E he)
    exact ⟨(erase_subset _ _).trans (hr E he).2.1,by omega⟩
  obtain ⟨u,rfl⟩ := card_eq_one.mp hs₁.2
  have h₀ : u ∈ W := singleton_subset_iff.mp hs₁.1
  refine ⟨u,mem_sdiff.mpr ⟨mem_filter.mpr ⟨h₀,?_⟩,?_⟩,rfl⟩
  · rwa [show insert u ({v} : Finset V) = insert v {u} by ext w;simp [or_comm]]
  · exact fun h => (mem_filter.mp h).2 hL

theorem binary (V : Type*) [DecidableEq V] (hp : 0 < p)
    (he : 8*q ≤ p) : LinkBound V 2 q p := by
  intro W K t hi v _ A ha hr hs
  rcases le_or_gt 1 (2 * blockedProb K W t v) with hv|hv
  · exact Or.inl hv
  have h := pair_sites hi hp hv ha hr hs
  have h₁ : spokes A v ⊆ (newBlocks K W {v}).image fun u => {u} := by
    intro F hf
    obtain ⟨u,hu,hu'⟩ := h F hf
    exact mem_image.mpr ⟨u,hu,hu'.symm⟩
  refine Or.inr ⟨spokes A v,⟨fun F hf => ⟨F,hf,Subset.rfl⟩,?_⟩,?_⟩
  · intro F hf
    obtain ⟨u,_,rfl⟩ := h F hf
    exact ⟨singleton_nonempty _,_,hf,Subset.rfl⟩
  · rw [bill_sum]
    calc
      _ = ∑ _ ∈ spokes A v, q := by
        refine sum_congr rfl fun F hf => ?_
        obtain ⟨u,_,rfl⟩ := h F hf
        rw [card_singleton,pow_one]
      _ = q * (spokes A v).card := by rw [sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ (p/8)*(newBlocks K W {v}).card :=
        mul_le_mul (by linarith) (Nat.cast_le.mpr ((card_le_card h₁).trans card_image_le))
          (Nat.cast_nonneg _) (by positivity)
      _ ≤ _ := hi.pins hp hv

end
end Flagship.Containers.Routing.Regular
