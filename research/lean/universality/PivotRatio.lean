import PivotScale

/-!
# Effect of deleting a small set on the number of possible incident cliques
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}


theorem choose_centres (hs : s ≤ n) (k : ℕ) :
    n.choose k * n ≤ (n-s).choose k * n + s*(n.choose k*k) := by
  obtain ⟨T,ht⟩ := powersetCard_nonempty.mpr (show s ≤ (univ : Finset (Fin n)).card by simpa using hs)
  have hc := (mem_powersetCard.mp ht).2
  let A := powersetCard k ((univ : Finset (Fin n)) \ T)
  have h₁ : A.card = (n-s).choose k := by
    unfold A
    rw [card_powersetCard,card_sdiff_of_subset (subset_univ _),hc]
    simp
  have h₂ : (layer n k).card = n.choose k := by simp [layer,card_powersetCard]
  let R := fun x : Fin n => above k {x}
  have h₃ : layer n k ⊆ A ∪ T.biUnion R := by
    intro E he
    by_cases hh : ∃ x ∈ T, x ∈ E
    · obtain ⟨x,hx,hy⟩ := hh
      exact mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr
        ⟨he,singleton_subset_iff.mpr hy⟩⟩)
    exact mem_union_left _ (mem_powersetCard.mpr
      ⟨fun x hx => mem_sdiff.mpr ⟨mem_univ _,fun ht => hh ⟨x,ht,hx⟩⟩,(mem_powersetCard.mp he).2⟩)
  have hu := ((card_le_card h₃).trans (card_union_le ..)).trans (Nat.add_le_add_left
    card_biUnion_le _)
  rw [←h₂,←h₁]
  refine (Nat.mul_le_mul_right n hu).trans ?_
  rw [add_mul,sum_mul]
  have h (x) (_ : x ∈ T) : (R x).card * n ≤ (layer n k).card * k := by
    simpa [R,above] using sample_step k (notMem_empty x)
  exact Nat.add_le_add_left (by simpa [sum_const,smul_eq_mul,hc] using sum_le_sum h) _

end
end Flagship.Containers.Routing.Universality.Pivot
