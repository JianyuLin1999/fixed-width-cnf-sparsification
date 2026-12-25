import JumpError
import JumpList

/-!
# Uniform upper bound below the critical price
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
theorem jump_weighted (hm' : 2 ≤ m) (hw : ∀ v, 0 < w v) (hr : ranked H W (m+1)) (hc : Costly H w T)
    (hd : Zone m δ) (hl : theta m-δ ≤ T) (hu : T ≤ theta m) (ht : 6 ≤ t)
    (hl' : horizon (m+1) (theta m) δ ≤ t) :
    exp (t*T) * survive H W w t ≤ ((m:ℝ)+1)+exp (-(t*(gapAt m T)))+error m*exp (-(t*(δ/4))) := by
  have ht' : 0 < t := by linarith
  have hT : 0 ≤ T := by linarith [hd.small,theta_one m]
  obtain ⟨A,ha,hs,hn,hm⟩ := cores (n:=m+2) hw hr hc (by linarith [hd.small,theta_one m])
    (hd.excludes hw hr hc hl hu)
  obtain ⟨C,F,e,hf,hp⟩ := scale_list hw hr (by omega : 12 ≤ m+12)
    (show m+1 ≤ 2^(m+12) from (show m+1 ≤ m+12 by omega).trans (Nat.lt_two_pow_self.le))
    ht'.le (by linarith [Nat.cast_nonneg (α:=ℝ) m] : (1:ℝ) ≤ (m:ℝ)+2) hn
  have h₁ := selected_cost hm' hw hr hc hd hl hu ht ha hs hf
  have h₂ := miss_all hw hr hc hT hd.pos ht' ((horizon_mono hT hu hd.pos (m+1)).trans hl') ha hm
  refine hp.trans (le_trans (add_le_add (add_le_add h₁ le_rfl)
    (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le)) ?_)
  exact error_bound hd ht'.le ha

theorem jump_upper (hm' : 2 ≤ m) (hd : Zone m δ) (hl : theta m-δ ≤ T) (hu : T ≤ theta m) (ht : 6 ≤ t)
    (hl' : horizon (m+1) (theta m) δ ≤ t) (strict : Bool) :
    exp (t*T) * worst (m+1) T t strict ≤ ((m:ℝ)+1)+exp (-(t*(gapAt m T)))+error m*exp (-(t*(δ/4))) := by
  rw [←le_div_iff₀' (exp_pos _)]
  refine dominate (by omega) (by linarith [hd.small,theta_one m]) (by linarith) strict ?_
  intro W H q hq hr hc
  rw [le_div_iff₀' (exp_pos _)]
  exact jump_weighted hm' (fun _ => hq) hr hc hd hl hu ht hl'

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
