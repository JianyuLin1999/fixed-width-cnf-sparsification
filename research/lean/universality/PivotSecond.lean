import PivotPortion
import PivotRepair

/-!
# A second packing covering all exceptional vertices
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}


theorem abundant_avoid (ha : abundant G d s) (hs : s ≤ n) (ht : 2 * T.card * s < n) :
    ∃ N, Tiles G d N ∧ Disjoint (holes N) T := by
  let L := (layer n s).filter (available G d)
  let R := fun x : Fin n => above s {x}
  by_contra! h
  have hl : L ⊆ T.biUnion R := by
    intro U hu
    obtain ⟨hu,⟨M,hm,rfl⟩⟩ := mem_filter.mp hu
    obtain ⟨x,hx,ht⟩ := not_disjoint_iff.mp (h M hm)
    exact mem_biUnion.mpr ⟨x,ht,above_iff.mpr
      ⟨(mem_powersetCard.mp hu).2,singleton_subset_iff.mpr hx⟩⟩
  have hr : L.card * n ≤ T.card * ((layer n s).card * s) := by
    refine (Nat.mul_le_mul_right _ ((card_le_card hl).trans card_biUnion_le)).trans ?_
    rw [sum_mul]
    have hu (x : Fin n) (_ : x ∈ T) : (R x).card * n ≤ (layer n s).card * s := by
      simpa [above,R] using sample_step s (notMem_empty x)
    simpa only [sum_const,smul_eq_mul] using sum_le_sum hu
  have h₁ : 3 * (layer n s).card * n ≤ 4 * L.card * n := Nat.mul_le_mul_right _ ha
  have h₂ := Nat.mul_lt_mul_of_pos_left ht (layer_pos hs)
  nlinarith

end
end Flagship.Containers.Routing.Universality.Pivot
