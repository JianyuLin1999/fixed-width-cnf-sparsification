import OneUniversal

/-!
# Maximum degree implies the clique one-density bound
-/
namespace Flagship.Containers.Routing.Universality
open Finset Function Fragments Sprinkle Filter
open scoped Classical Topology
noncomputable section
variable {n i j k l m Δ : ℕ} {p q x y z u a b d t δ ρ α ε ω : ℝ}

theorem supported {F : Host n} {E : Finset (Fin n)} (he : E ∈ F) :
    E ⊆ vertices F := fun _ hv => mem_biUnion.mpr ⟨E,he,hv⟩

theorem handshake {F : Host n} (hh : F ⊆ pairs n) (hd : Deg F Δ) :
    2 * F.card ≤ (vertices F).card * Δ := by
  have he : ∀ E ∈ F, ∑ v ∈ vertices F, (if v ∈ E then 1 else 0 : ℕ) = 2 := by
    intro E he
    rw [←card_filter,filter_mem_eq_inter,inter_eq_right.mpr (supported he)]
    exact (mem_powersetCard.mp (hh he)).2
  calc
    _ = ∑ _ ∈ F, (2:ℕ) := by simp [Nat.mul_comm]
    _ = _ := (sum_congr rfl he).symm
    _ = ∑ v ∈ vertices F, ∑ E ∈ F, (if v ∈ E then 1 else 0 : ℕ) := sum_comm
    _ ≤ ∑ _ ∈ vertices F, Δ := by
      refine sum_le_sum fun v _ => ?_
      rw [←card_filter]
      exact hd v
    _ = _ := by simp

theorem complete_size {F : Host n} (hh : F ⊆ pairs n) :
    F.card ≤ (vertices F).card.choose 2 := by
  rw [←card_powersetCard]
  exact card_le_card fun E he => mem_powersetCard.mpr
    ⟨supported he,(mem_powersetCard.mp (hh he)).2⟩

theorem degree_one {H : Host n} (hh : H ⊆ pairs n) (hd : Deg H Δ) :
    One H (((Δ:ℝ)+1)/2) := by
  intro F hf hF
  have h₁ := hf.trans hh
  have hd' : Deg F Δ := fun v =>
    (card_le_card (filter_subset_filter (fun E => v ∈ E) hf)).trans (hd v)
  have h₂ := handshake h₁ hd'
  have h₃ := complete_size h₁
  rw [Nat.choose_two_right] at h₃
  obtain ⟨E,he⟩ := hF
  have h₄ : 2 ≤ (vertices F).card := by
    rw [←(mem_powersetCard.mp (h₁ he)).2]; exact card_le_card (supported he)
  have h₅ : 2 * F.card ≤ (Δ+1)*((vertices F).card-1) := by
    by_cases h : (vertices F).card ≤ Δ+1
    · exact (show 2*F.card ≤ (vertices F).card*((vertices F).card-1) by omega).trans
        (Nat.mul_le_mul_right _ h)
    nlinarith [Nat.sub_add_cancel (show 1 ≤ (vertices F).card by omega)]
  have h₆ : 2 * (F.card:ℝ) ≤ ((Δ:ℝ)+1)*((vertices F).card-1:ℝ) := by
    rw [←Nat.cast_one (R:=ℝ),←Nat.cast_sub (by omega : 1 ≤ (vertices F).card)]
    exact_mod_cast h₅
  linarith

end
end Flagship.Containers.Routing.Universality
