import EnvelopeGap

/-!
# All members of an extremal downset satisfy an insertion bound
-/
namespace Flagship.Containers.Routing.Envelope
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R d₀ : ℝ} {m k n r i h s l j d : ℕ} {v : V}

theorem all_lower (ht : 0 ≤ t) (hu : 0 ≤ u) (ha : Allows H W X K) :
    Sprinkle.Z K W t ∅ ≤ value H W t u X * Sprinkle.Z K W u ∅ := by
  by_cases hl : Legal K ∅
  · exact (div_le_iff₀ (Z_pos hu hl W)).mp (lower ha t u)
  · rw [Z_zero hl];exact mul_nonneg (val_nn ht hu _ _ _) (Z_nonneg hu _ _ _)

theorem local_change (ht : 0 ≤ t) (hu : 0 ≤ u) (hx : Legal H X)
    (ha : Allows H W X K) (he : ratio K W t u = value H W t u X) (hy : Y ⊆ W) :
    value H W t u X * (chance u ^ Y.card * Sprinkle.Z K W u Y) ≤
      chance t ^ Y.card * Sprinkle.Z K W t Y := by
  have hh : Allows H W X (insert Y K) := fun U hU hl =>
    ha U hU (fun E hE => hl E (mem_insert_of_mem hE))
  have hv := all_lower ht hu hh
  have hu' := Z_pos hu (att_legal ht hu hx he) W
  have hw := (div_eq_iff hu'.ne').mp he
  rw [start,start] at hv hw
  rw [←DualTime.deletion hy,←DualTime.deletion hy]
  linarith

theorem chance_ratio (hp : 0 < p) (ht : p/2 ≤ t) (ht' : t ≤ p) (hu : p ≤ 1) :
    0 < chance t ∧ (1/16:ℝ)*chance t ≤ chance (p/8) := by
  have h₀ : 0 < t := by linarith
  have h₁ := chance_half (by positivity : 0 ≤ p/8) (by linarith)
  have h₂ : chance t ≤ t := by unfold chance;linarith [Real.add_one_le_exp (-t)]
  exact ⟨by linarith [chance_half h₀.le (ht'.trans hu)],by linarith⟩

theorem local_ratio (hp : 0 < p) (ht : p/2 ≤ t) (ht' : t ≤ p) (hu : p ≤ 1)
    (hx : Legal H X) (ha : Allows H W X K)
    (he : ratio K W t (p/8) = value H W t (p/8) X)
    (hy : Y ⊆ W) (hl : Legal K Y) :
    (1/16:ℝ)^Y.card * value H W t (p/8) X ≤ value H W t (p/8) (X ∪ Y) := by
  obtain ⟨hc,hc'⟩ := chance_ratio hp ht ht' hu
  have hp' : 0 ≤ p/8 := by positivity
  have ht₀ : 0 ≤ t := by linarith
  have hz := Z_pos hp' hl W
  have hv := val_pos ht₀ hp' hx W
  refine le_of_mul_le_mul_left ?_ (pow_pos hc Y.card)
  calc
    _ = value H W t (p/8) X * ((1/16:ℝ)*chance t)^Y.card := by rw [mul_pow];ring
    _ ≤ value H W t (p/8) X * (chance (p/8))^Y.card := by gcongr
    _ ≤ chance t^Y.card * (Sprinkle.Z K W t Y / Sprinkle.Z K W (p/8) Y) := by
      rw [←mul_div_assoc,le_div_iff₀ hz,mul_assoc]
      exact local_change ht₀ hp' hx ha he hy
    _ ≤ _ := mul_le_mul_of_nonneg_left (continue_le ha hy _ _) (by positivity)

end
end Flagship.Containers.Routing.Envelope
