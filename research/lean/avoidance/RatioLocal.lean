import RatioGap

/-!
# All members of an extremal downset satisfy an insertion bound
-/
namespace Flagship.Containers.Routing.RatioBound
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

theorem chance_ratio (hp : 0 < p) (ht : 3*p/4 ≤ t) (ht' : t ≤ p) (hu : p ≤ 1) :
    0 < chance t ∧ (1/4:ℝ)*chance t ≤ chance (p/4) := by
  have h₀ : 0 < t := by linarith
  have h₁ : ∀ x : ℝ, chance (x+x) ≤ 2*chance x := by
    intro x
    unfold chance
    rw [neg_add,Real.exp_add]
    linarith [sq_nonneg (1-Real.exp (-x))]
  have h₂ : chance t ≤ chance p := by
    unfold chance
    exact sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) _
  refine ⟨by linarith [chance_half h₀.le (ht'.trans hu)],?_⟩
  have h₃ := h₁ (p/2)
  have h₄ := h₁ (p/4)
  rw [show p/2+p/2=p by ring] at h₃
  rw [show p/4+p/4=p/2 by ring] at h₄
  linarith

theorem local_ratio (hp : 0 < p) (ht : 3*p/4 ≤ t) (ht' : t ≤ p) (hu : p ≤ 1)
    (hx : Legal H X) (ha : Allows H W X K)
    (he : ratio K W t (p/4) = value H W t (p/4) X)
    (hy : Y ⊆ W) (hl : Legal K Y) :
    (1/4:ℝ)^Y.card * value H W t (p/4) X ≤ value H W t (p/4) (X ∪ Y) := by
  obtain ⟨hc,hc'⟩ := chance_ratio hp ht ht' hu
  have hp' : 0 ≤ p/4 := by positivity
  have ht₀ : 0 ≤ t := by linarith
  have hz := Z_pos hp' hl W
  have hv := val_pos ht₀ hp' hx W
  refine le_of_mul_le_mul_left ?_ (pow_pos hc Y.card)
  calc
    _ = value H W t (p/4) X * ((1/4:ℝ)*chance t)^Y.card := by rw [mul_pow];ring
    _ ≤ value H W t (p/4) X * (chance (p/4))^Y.card := by gcongr
    _ ≤ chance t^Y.card * (Sprinkle.Z K W t Y / Sprinkle.Z K W (p/4) Y) := by
      rw [←mul_div_assoc,le_div_iff₀ hz,mul_assoc]
      exact local_change ht₀ hp' hx ha he hy
    _ ≤ _ := mul_le_mul_of_nonneg_left (continue_le ha hy _ _) (by positivity)

end
end Flagship.Containers.Routing.RatioBound
