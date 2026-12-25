import SpectrumRate
import SpectrumHalf

/-!
# An exponential penalty outside the list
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

def horizon (r : ℕ) (T δ : ℝ) :=
  max (2 * onset r T (δ / 4)) (4 * onset r (2 * (T + δ)) (δ / 2))

theorem onset_mono (ha : 0 ≤ a) (hab : a ≤ b) (he : 0 < ε) (r : ℕ) :
    onset r a ε ≤ onset r b ε := by
  unfold onset
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (by linarith) he.le) _

theorem horizon_mono (ha : 0 ≤ a) (hab : a ≤ b) (hd : 0 < δ) (r : ℕ) :
    horizon r a δ ≤ horizon r b δ := by
  unfold horizon
  exact max_le_max (mul_le_mul_of_nonneg_left
    (onset_mono ha hab (by positivity) _) (by norm_num))
    (mul_le_mul_of_nonneg_left
      (onset_mono (by positivity) (by linarith) (by positivity) _) (by norm_num))

theorem horizon_rank (hr : m ≤ r) (T δ : ℝ) : horizon m T δ ≤ horizon r T δ := by
  unfold horizon onset
  gcongr

theorem miss_all (hw : ∀ v, 0 < w v) (hr : ranked H W r)
    (hc : Costly H w T) (hT : 0 ≤ T) (hd : 0 < δ)
    (ht : 0 < t) (hl : horizon r T δ ≤ t)
    (ha : A.card ≤ n) (hm : ∀ X, Good H w T δ X → ∃ B ∈ A, Disjoint B X) :
    mean W w t (left H A) ≤ 2^n * exp (-(t*(T+δ/4))) := by
  have ht' : 0 < t/2 := by positivity
  let c := exp (-(t/2*(T+3*δ/4)))
  have hl' := max_le_iff.mp hl
  have h₁ := rate hw hr hc hT (show 0 < δ/4 by positivity) ht' (by linarith [hl'.1])
  conv_lhs => rw [show t = t/2+t/2 by ring]
  refine (prob_left H A W hw ht'.le ha).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans (b:=c * survive H W w (t/2))
  · rw [survive,←Profile.times]
    apply Profile.monotone ht'.le (fun v _ => (hw v).le)
    intro X _
    rw [mul_comm c]
    split
    next h =>
      apply bad hw hr _ hT hd ht' (by linarith [hl'.2])
      intro hx
      obtain ⟨B,hb,hB⟩ := hm X hx
      exact h B hb hB
    exact mul_nonneg (okay_nn _ _) (exp_pos _).le
  refine le_trans (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ c from (exp_pos _).le)) ?_
  unfold c
  rw [←exp_add]
  exact exp_le_exp.mpr (by linarith)

end
end Flagship.Containers.Routing.Precision.Spectrum
