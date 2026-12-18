import DyadFloor
import PeakAvoid

/-!
# Hereditary comparisons at an instance that violates the proposed line
-/
namespace Flagship.Containers.Routing.Precision.Dyad
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}
variable {σ θ η ρ θ₀ B₁ U₀ α₀ b₀ x₀ : ℝ} {y₀ : V}
open Real

theorem expose (hr : ranked H W 2) (hw : ∀ v, 0 < w v) (ht : 0 ≤ t)
    (hc : Costly H w T) (h₀ : 0 ≤ t-b) (h : Dloss H W w t < (t-b)*T)
    (ih : ∀ (U : Finset V), #U < #W → ∀ (G : Graph V), ranked G U 2 →
      ∀ x, Costly G w x → 0 < x → (t-b)*x ≤ Dloss G U w t) :
    Exposed H W w t b := by
  intro S hs
  rcases eq_empty_or_nonempty S with rfl|hn
  · simp [outside]
  have hs' := hn.card_pos
  have hw' := card_le_card hs
  have hlt : #(W \ S) < #W := by rw [card_sdiff_of_subset hs]; omega
  obtain ⟨ha,ha'⟩ := Profile.safe (outside_rank hr S).base ht (fun v _ => hw v)
  have hl : (t-b)*(T-∑ v ∈ S, w v) ≤ Dloss (outside H S) (W \ S) w t := by
    rcases le_or_gt (T-∑ v ∈ S, w v) 0 with hg | hg
    · exact (mul_nonpos_of_nonneg_of_nonpos h₀ hg).trans ha'
    exact ih _ hlt _ (outside_rank hr S) _ (outside_budget hw hc S) hg
  have hp := (Profile.safe hr.base ht (fun v _ => hw v)).1
  unfold Dloss at hl h
  rw [←log_le_log_iff (mul_pos (exp_pos _) ha) (mul_pos (exp_pos _) hp),
    log_mul (exp_pos _).ne' ha.ne',log_mul (exp_pos _).ne' hp.ne',log_exp,log_exp]
  linarith only [hl,h]

end
end Flagship.Containers.Routing.Precision.Dyad
