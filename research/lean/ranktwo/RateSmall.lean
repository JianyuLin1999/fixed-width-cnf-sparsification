import RateMark

/-!
# The perturbation and degree bounds for times up to one
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

def shortSlope (K : ℝ) := (spare K * shortEvidence K / 8)/(30000*K)

theorem shortSlope_pos (hk : 0 < K) : 0 < shortSlope K :=
  div_pos (div_pos (mul_pos (spare_pos hk) (shortEvidence_pos hk)) (by norm_num)) (by positivity)

theorem short_small (ht : Regime K t) (hs : t ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ t) :
    Small K (shortSlope K*(t-a)) := by
  have hk := ht.pos
  have hp := shortSlope_pos hk
  have h₁ := le_trans (mul_le_of_le_one_right hp.le (by linarith : t-a ≤ 1))
    (show shortSlope K ≤ spare K/(512*K^3) by
      unfold shortSlope shortEvidence
      field_simp
      linarith [spare_pos hk,mul_le_mul_of_nonneg_right
        (exp_le_one_iff.mpr (by norm_num : (-8:ℝ) ≤ 0)) (spare_pos hk).le])
  refine ⟨mul_nonneg hp.le (sub_nonneg.mpr ha'),h₁.trans ?_,?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h₂ : K ≤ K^3 := le_self_pow₀ (by linarith [ht.large]) (by decide)
    linarith only [h₂,mul_le_mul_of_nonneg_right ht.spare_small hk.le,hk]
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp h₁

theorem Control.short_degree (h : Control H W w t ε) (hb : Based H W)
    (hw : ∀ v, 0 < w v) (ht : Regime K t) (he : Small K ε) (hs : t ≤ 1) :
    ∀ v ∈ W, deg H W w v ≤ 2 := by
  intro v hv
  have hh := ceiling ht.time (limit_eq ht.time).le
  rcases le_total (deg H W w v) (limit t) with hu|hu
  · linarith
  have hk := ht.pos
  have hl : 0 ≤ deg H W w v-1 := by linarith [ht.limit_lo,show 0 < 1/(3*K) by positivity]
  linarith only [hh,hs,he.close ht (h.cap hb hw ht he hv) hu,
    mul_le_mul_of_nonneg_right ht.spare_small hl]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
