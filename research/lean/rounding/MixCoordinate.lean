import MixValue

/-!
# Two branches under a product of survival probabilities
-/
namespace Flagship.Containers.Routing.Rounding.Mixture
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W U X Y S F E : Finset V} {v₀ : V}
variable {a : I → ℝ} {p q : V → ℝ} {b c t s x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable {f g : I → ℝ}

theorem coordinate (ht : 0 < t) (hu : t < 1) (ha : ∀ i ∈ J, 0 ≤ a i)
    (hf : ∀ i ∈ J, 0 < f i) (hg : ∀ i ∈ J, 0 ≤ g i ∧ g i ≤ f i)
    (hl : value J a f ≤ x) (hy : 0 ≤ y)
    (hh : ∀ B ⊆ J, (∑ i ∈ B, a i) < 1 → (∀ i ∈ J, i ∉ B → 0 < g i) →
      value J a (fun i => if i ∈ B then f i else g i) ≤ y) :
    value J a (fun i => (1-t)*f i + t*g i) ≤ (1-t)*x + t*y := by
  let u (i : I) := g i / f i
  let b := ∑ i ∈ J, a i * increment t (u i)
  have hr : ∀ i ∈ J, 0 ≤ u i ∧ u i ≤ 1 := fun i hj =>
    ⟨div_nonneg (hg i hj).1 (hf i hj).le,(div_le_one (hf i hj)).mpr (hg i hj).2⟩
  have he : value J a (fun i => (1-t)*f i + t*g i) = value J a f * exp (-b) := by
    rw [value,value,←exp_add]
    unfold b increment
    simp only [mul_neg,sum_neg_distrib,neg_neg,←sum_add_distrib]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hp := hf i hi
    have hn := (hr i hi).1
    rw [←mul_add,←log_mul hp.ne' (show 1-t+t*u i ≠ 0 by nlinarith)]
    congr 2
    unfold u
    field_simp
  rw [he]
  have he₁ := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hu.le)
  have hp := value_pos J a f
  rcases le_or_gt (exp (-b)) (1-t) with hlo|hhi
  · nlinarith only [he₁,mul_le_mul_of_nonneg_left hlo hp.le,mul_nonneg ht.le hy]
  obtain ⟨B,hb,h₁,h₂,h₃⟩ := choose_low ht hu ha hr (show _ = b from rfl) hhi
  have h₄ := hh B hb h₁ fun i hi hn => (div_pos_iff_of_pos_right (hf i hi)).mp (h₂ i hi hn)
  let z i := if i ∈ B then 1 else u i
  have hz : ∀ i ∈ J, 0 < z i := fun i hi => by
    dsimp [z]; split
    · exact one_pos
    exact h₂ i hi (by assumption)
  have h₅ : value J a f * value J a z ≤ y := by
    rw [← scale_value hf hz]
    refine le_of_eq_of_le ?_ h₄
    unfold value
    congr 1
    refine sum_congr rfl fun i hi => ?_
    by_cases hn : i ∈ B
    · simp [z,hn]
    simp [z,u,hn,mul_div_cancel₀ _ (hf i hi).ne']
  have h₆ := mul_le_mul_of_nonneg_left h₃ hp.le
  change _ ≤ _ * (1-t+t*value J a z) at h₆
  nlinarith only [he₁,h₆,mul_le_mul_of_nonneg_left h₅ ht.le]

end
end Flagship.Containers.Routing.Rounding.Mixture
