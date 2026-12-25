import JumpUpper
import JumpLower
import SpectrumUniformLimit

/-!
# Uniform approximation below the critical price
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Onset
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable {L R S₀ : Finset I} {i₀ j₀ : I} {u : I → ℝ} {f g : Finset I → ℝ}
def ramp (m : ℕ) (T t : ℝ) := ((m:ℝ)+1) + exp (-(t*max 0 (gapAt m T)))

def Approx (m : ℕ) (a b : ℝ) :=
  ∃ C η L : ℝ, 0 < C ∧ 0 < η ∧ 0 < L ∧
    ∀ x, a ≤ x → x ≤ b → ∀ t ≥ L, ∀ strict : Bool,
      |exp (t*x)*worst (m+1) x t strict - ramp m x t| ≤ C * exp (-(t*η))

theorem Approx.join (h₁ : Approx m a b) (h₂ : Approx m b c) : Approx m a c := by
  obtain ⟨C,η,L,hC,hη,hL,h₁⟩ := h₁
  obtain ⟨D,ε,M,hD,hε,hM,h₂⟩ := h₂
  refine ⟨C+D,min η ε,max L M,by positivity,by positivity,by positivity,?_⟩
  intro x hx hx' t ht strict
  obtain ⟨htL,htM⟩ := max_le_iff.mp ht
  have ht' := hL.trans_le htL
  rcases le_total x b with h|h
  · exact (h₁ x hx h t htL strict).trans (mul_le_mul (le_add_of_nonneg_right hD.le)
      (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (min_le_left _ _) ht'.le)))
      (exp_pos _).le (by positivity))
  exact (h₂ x h hx' t htM strict).trans (mul_le_mul (le_add_of_nonneg_left hC.le)
    (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (min_le_right _ _) ht'.le)))
    (exp_pos _).le (by positivity))


theorem ramp_near (hm : 2 ≤ m) (hd : Zone m δ) : Approx m (theta m-δ) (theta m) := by
  have he := error_pos m
  refine ⟨error m+((m:ℝ)+2)^2,δ/4,max 6 (horizon (m+1) (theta m) δ),by positivity,
    div_pos hd.pos (by norm_num),lt_of_lt_of_le (by norm_num) (le_max_left _ _),?_⟩
  intro x hl hu t ht strict
  obtain ⟨ht,ht'⟩ := max_le_iff.mp ht
  have ht₀ : 0 < t := by linarith
  have hg : 0 ≤ gapAt m x := by
    rw [gap_eq (by omega)]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hu)
  rw [ramp,max_eq_right hg]
  refine abs_le.mpr ⟨?_,?_⟩
  · have h₁ := jump_lower hd hm hl hu ht₀ strict
    have h₂ : ((m:ℝ)+2)^2 * exp (-(t/4)) ≤
        (error m+((m:ℝ)+2)^2) * exp (-(t*(δ/4))) := by
      apply mul_le_mul (le_add_of_nonneg_left he.le) _ (exp_pos _).le (by positivity)
      exact exp_le_exp.mpr (by nlinarith [hd.small])
    linarith only [h₁,h₂]
  have h₁ := jump_upper hm hd hl hu ht ht' strict
  have h₂ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (a:=error m)
    (sq_nonneg ((m:ℝ)+2))) (exp_pos (-(t*(δ/4)))).le
  linarith only [h₁,h₂]

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
