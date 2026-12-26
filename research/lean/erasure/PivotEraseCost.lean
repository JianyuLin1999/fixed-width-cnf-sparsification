import PivotEraseInput

/-!
# Charging the input side of the switch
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

theorem source_cost (hr : ranked G W k) (hx : Legal G X) (hq : 0 ≤ q) :
    bill q (big G k X) ≤
      ∑ d ∈ records W G k, q^d.2.1.card * source G d X := by
  let r := records W G k
  let g := fun d : Record V => d.2.1
  let b := fun d : Record V => q^d.2.1.card * source G d X
  have hn (d : Record V) : 0 ≤ b d :=
    mul_nonneg (pow_nonneg hq _) (pinned_nn _ _ _ _ _)
  have hm : ∀ d ∈ r, g d ∈ W.powerset := by
    rintro ⟨i,F,E⟩ hd
    exact mem_powerset.mpr (record_iff.mp hd).2.1
  have hw : big G k X ⊆ W.powerset := by
    intro F hf
    obtain ⟨E,he,rfl⟩ := (lives (big_live hf)).1
    exact mem_powerset.mpr (sdiff_subset.trans (hr _ he).2.1)
  rw [bill_sum,←sum_fiberwise_of_maps_to hm b]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hw (f:=fun F =>
    ∑ d ∈ r with g d = F, b d) (fun _ _ _ => sum_nonneg (fun d _ => hn d)))
  apply sum_le_sum
  intro F hf
  obtain ⟨d,hd,he,h₁⟩ := record_exists hr hx hf
  have hl := single_le_sum (f:=b) (s:=r.filter (fun d => g d = F))
    (fun d _ => hn d) (mem_filter.mpr ⟨hd,he⟩)
  simpa only [show b d = q^F.card by simp [b,he,h₁]] using hl

end
end Flagship.Containers.Routing.Erasure
