import SoftSplit

/-!
# Bounding the total penalty from edges missing two or more points
-/
namespace Flagship.Containers.Routing.Soft
open Finset Function Fragments Shadow
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A B G : Graph V}
variable {W X Y Z E F S T P R : Finset V} {v : V} {f g : Finset V → ℝ}
variable {a b t x q u c y δ : ℝ} {k n m d : ℕ}

def First (H : Graph V) (X S : Finset V) : Prop :=
  ∀ E ∈ H, 2 ≤ (E \ X).card → E \ X ⊆ S \ X → S.card ≤ E.card

theorem small_piece (hl : Light H x) (hx : 0 ≤ x)
    (hf : First H X S) (hs : F ⊆ S) :
    ∑ E ∈ H, piece x X F E ≤ 1 / 2^S.card := by
  by_cases hn : 2 ≤ F.card
  · have ht : ∑ E ∈ H, piece x X F E = ∑ E ∈ above H F, piece x X F E := by
      refine (sum_subset (filter_subset _ _) ?_).symm
      intro E he h
      have hp : E \ X ≠ F := fun hp =>
        h (mem_filter.mpr ⟨he,hp ▸ (sdiff_subset : E \ X ⊆ E)⟩)
      simp [piece,hp]
    rw [ht]
    refine le_trans ?_ (div_le_div_of_nonneg_right (hl F hn)
      (show 0 ≤ (2:ℝ)^S.card by positivity))
    rw [sum_div]
    refine sum_le_sum fun E he => ?_
    rw [piece]
    split
    · rename_i h
      have hr := hf E (mem_filter.mp he).1 (by rwa [h.2]) (by
        intro v hv
        exact mem_sdiff.mpr ⟨hs (h.2 ▸ hv),(mem_sdiff.mp hv).2⟩)
      exact div_le_div_of_nonneg_left (pow_nonneg hx _) (by positivity)
        (pow_le_pow_right₀ (by norm_num) hr)
    · positivity
  · simp only [piece,hn,false_and,if_false,sum_const_zero]
    positivity

theorem many (hl : Light H x) (hx : 0 ≤ x) (hf : First H X S) :
    ∑ E ∈ H, ∑ F ∈ S.powerset, piece x X F E ≤ 1 := by
  rw [sum_comm]
  refine (sum_le_sum fun F h => small_piece hl hx hf (mem_powerset.mp h)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

end
end Flagship.Containers.Routing.Soft
