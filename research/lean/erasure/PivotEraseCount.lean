import PivotEraseFibers

/-!
# Output records are counted by blocked vertices
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

variable [DecidableEq V]

theorem target_charge (ht : Frontier W K G k) (hk : IdealOn W K) (Y : Finset V) :
    (∑ d ∈ records W G k, target G d Y) ≤ (2:ℝ)^k * (boundary W K Y).card := by
  have hl : Set.MapsTo (fun d : Record V => d.1)
      ↑(output W G k Y) ↑(boundary W K Y) := by
    rintro ⟨i,F,E⟩ hd
    obtain ⟨hr,ho⟩ := output_mem.mp hd
    exact (ho.block ht hk hr).1
  have hn : (output W G k Y).card ≤ 2^k * (boundary W K Y).card := by
    rw [card_eq_sum_card_fiberwise hl]
    refine le_trans (sum_le_sum (fun i _ => output_fiber ht hk i Y)) ?_
    rw [sum_const,smul_eq_mul,mul_comm]
  have he : (∑ d ∈ records W G k, target G d Y) = ((output W G k Y).card:ℝ) := by
    unfold output
    rw [←sum_boole]
    apply sum_congr rfl
    rintro ⟨i,F,E⟩ hd
    exact target_value hd Y
  rw [he]
  exact_mod_cast hn

end
end Flagship.Containers.Routing.Erasure
