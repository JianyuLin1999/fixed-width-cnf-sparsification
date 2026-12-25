import SpectrumPrefix
import ProfileEstimate

/-!
# An explicit time for a prescribed error in the exponent
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

def onset (r : ℕ) (T ε : ℝ) := 64*r*((T+ε)/ε)^2

theorem rate (hw : ∀ v, 0 < w v) (hr : ranked H W r) (hc : Costly H w T)
    (hT : 0 ≤ T) (he : 0 < ε) (ht : 0 < t) (hl : onset r T ε ≤ t) :
    survive H W w t ≤ exp (-(t*(T-ε))) := by
  have hu : 1 ≤ (T+ε)/ε := by rw [le_div_iff₀ he]; linarith
  obtain ⟨G,hg,h⟩ := Profile.estimate hr (fun v _ => hw v) hu ht hl
  have h₁ : 1 / (4*((T+ε)/ε)) * T ≤ ε := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
    field_simp
    linarith
  have h₂ : 0 ≤ 1 - 1 / (4*((T+ε)/ε)) := by
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    linarith
  refine h.trans (exp_le_exp.mpr (neg_le_neg ?_))
  rw [mul_comm _ t,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by
    linarith [mul_le_mul_of_nonneg_left (hc G (to_hits hg)) h₂]) ht.le

theorem bad (hw : ∀ v, 0 < w v) (hr : ranked H W r)
    (hx : ¬ Good H w T δ X) (hT : 0 ≤ T) (hd : 0 < δ) (ht : 0 < t)
    (hl : onset r (2 * (T+δ)) (δ/2) ≤ t/2) :
    mean W w t (fun Y => okay H (X ∪ Y)) ≤ okay H X * exp (-(t*(T+3*δ/4))) := by
  by_cases h : Legal H X
  · rw [okay,if_pos h,one_mul]
    have hu : Costly (live H X) (fun v => 2 * w v) (2 * (T+δ)) :=
      Classical.byContradiction fun hu => hx ⟨h,hu⟩
    refine le_trans (project hw ht.le (H:=H) (A:=live H X)
      (fun _ _ => live_legal)) ?_
    rw [←rescale W (live H X) w t (by norm_num : (0:ℝ) < 2)]
    refine le_trans (rate (fun v => mul_pos (by norm_num : (0:ℝ) < 2) (hw v))
      (live_rank hr X) hu (by positivity) (by positivity) (by positivity) hl) ?_
    apply exp_le_exp.mpr; linarith
  rw [absent h,okay,if_neg h,zero_mul]

end
end Flagship.Containers.Routing.Precision.Spectrum
