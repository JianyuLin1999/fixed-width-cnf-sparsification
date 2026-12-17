import PivotNeed

/-!
# First-moment estimate for an eligible graph
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}


def occasions (s D : ℕ) (C : Host n) :=
  (layer n s).filter (fun U => eligible D U C)

theorem occasions_bound (hn : 0 < n) (hs : s ≤ m) (hd : 0 < D) (C : Host n) :
    ((occasions s D C).card:ℝ) ≤ (2:ℝ)^(vertices C).card *
      ((layer n s).card * ((m:ℝ)/n)^(need D C)) := by
  let I := powersetCard (need D C) (vertices C)
  have ha : occasions s D C ⊆ I.biUnion (above s) := by
    intro U hu
    obtain ⟨hU,he⟩ := mem_filter.mp hu
    obtain ⟨T,ht⟩ := powersetCard_nonempty.mpr (need_sample hd he)
    obtain ⟨ht₁,ht₂⟩ := mem_powersetCard.mp ht
    exact mem_biUnion.mpr ⟨T,mem_powersetCard.mpr ⟨ht₁.trans inter_subset_left,ht₂⟩,
      mem_filter.mpr ⟨hU,ht₁.trans inter_subset_right⟩⟩
  have hx : ((occasions s D C).card:ℝ) ≤ ∑ T ∈ I, ((above s T).card:ℝ) := by
    exact_mod_cast (card_le_card ha).trans card_biUnion_le
  have hh (T) (ht : T ∈ I) : ((above s T).card:ℝ) ≤
      (layer n s).card * ((m:ℝ)/n)^(need D C) := by
    rw [←(mem_powersetCard.mp ht).2]
    exact sample_le hn hs T
  refine (hx.trans (sum_le_sum hh)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  unfold I
  rw [card_powersetCard]
  exact_mod_cast Nat.choose_le_two_pow ..

end
end Flagship.Containers.Routing.Universality.Pivot
