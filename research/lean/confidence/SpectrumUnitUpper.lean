import SpectrumUnitList

/-!
# Uniform second-order upper bound at and just below the unit price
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

def unitError (r h : ℕ) := (r:ℝ)*exp (4*delay h)+2^r

theorem unit_error_pos (r h : ℕ) : 0 < unitError r h := by unfold unitError; positivity

theorem unit_error_mono (hm : m ≤ r) (h : ℕ) : unitError m h ≤ unitError r h := by
  unfold unitError
  gcongr
  norm_num

theorem Margin.upper (hd : Margin r δ) (hw : ∀ v, 0 < w v) (hr : ranked H W r)
    (hh : 12 ≤ h) (hr' : r ≤ 2^h) (hc : Costly H w T)
    (hl : 1-δ/8 ≤ T) (hu : T ≤ 1) (ht : 6 ≤ t) (ho : horizon r 1 δ ≤ t) :
    survive H W w t + exp (-t) ≤ exp (-(t*T)) + r * exp (-t) +
      unitError r h * exp (-(t*(1+δ/8))) := by
  have hT : 0 ≤ T := by linarith [hd.small]
  have ht' : 0 < t := by linarith
  have h₀ : 1-δ ≤ T := by linarith [hd.pos]
  obtain ⟨A,ha,hs,hn,hm⟩ := cores hw hr hc (by linarith [hd.small])
    (hd.exclude hw hr hc h₀ (by linarith [hd.pos]))
  obtain ⟨C,F,e,hf,hp⟩ := scale_list_raw hw hr hh hr' ht'.le (by norm_num : (1:ℝ) ≤ 4) hn
  have h₁ := hd.list hw hr hc h₀ hu ht ha hs hf
  have h₂ := miss_all hw hr hc hT hd.pos ht' ((horizon_mono hT hu hd.pos r).trans ho) ha hm
  have h₃ : exp (4*delay h-t*(T-δ)-t/4) ≤ exp (4*delay h)*exp (-(t*(1+δ/8))) := by
    rw [←exp_add]
    exact exp_le_exp.mpr (by nlinarith [hd.small])
  have h₄ := mul_le_mul (show (A.card:ℝ) ≤ r by exact_mod_cast ha)
    h₃ (exp_pos _).le (Nat.cast_nonneg _)
  have h₅ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left (show 1+δ/8 ≤ T+δ/4 by linarith) ht'.le)))
    (show (0:ℝ) ≤ 2^r by positivity)
  unfold unitError
  linarith only [hp,h₁,h₂,h₄,h₅]

end
end Flagship.Containers.Routing.Precision.Spectrum
