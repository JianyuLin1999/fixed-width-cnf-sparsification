import JumpRamp
import JumpValue

/-!
# The first transition law in every rank above two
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
theorem ramp_left (hm : 2 ≤ m) (hd : Zone m δ) : Approx m 1 (theta m-δ) := by
  have ha := first_plateau (by omega : 1 ≤ m) (T:=1) le_rfl
    (show 1 < theta m by linarith [hd.interior hm,hd.pos])
  have hb := first_plateau (by omega : 1 ≤ m) (hd.interior hm).le
    (show theta m-δ < theta m by linarith [hd.pos])
  obtain ⟨C,η,L,hC,hη,hL,h⟩ := uniform (by omega) (by norm_num : (0:ℝ) ≤ 1)
    (hd.interior hm).le (ha.trans hb.symm)
  have hd' := hd.pos
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  refine ⟨C+1,min η δ,L,by positivity,by positivity,hL,?_⟩
  intro x hl hu t ht strict
  have ht' := hL.trans_le ht
  have h₁ := h x hl hu t ht strict
  rw [ha] at h₁
  rw [Nat.cast_succ] at h₁
  have hx : δ ≤ gapAt m x := by
    rw [gap_eq (by omega)]
    exact (le_mul_of_one_le_left hd.pos.le hm').trans (mul_le_mul_of_nonneg_left
      (by linarith) (by positivity))
  have h₂ : exp (-(t*η)) ≤ exp (-(t*min η δ)) :=
    exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (min_le_left _ _) ht'.le))
  have h₃ : exp (-(t*max 0 (gapAt m x))) ≤ exp (-(t*min η δ)) :=
    exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (hx.trans (le_max_right _ _))) ht'.le))
  rw [ramp]
  obtain ⟨h₁,h₄⟩ := abs_le.mp h₁
  exact abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_left h₂ hC.le],
    by linarith [mul_le_mul_of_nonneg_left h₂ hC.le,exp_pos (-(t*max 0 (gapAt m x)))]⟩

theorem ramp_right (hm : 2 ≤ m) (hs : theta m ≤ T) (hb : index (m+1) T = m+2) :
    Approx m (theta m) T := by
  have ha : index (m+1) (theta m) = m+2 := value hm
  obtain ⟨C,η,L,hC,hη,hL,h⟩ := uniform (by omega) (show 0 ≤ theta m by linarith [theta_one m])
    hs (ha.trans hb.symm)
  refine ⟨C,η,L,hC,hη,hL,?_⟩
  intro x hx hx' t ht strict
  have h₀ := h x hx hx' t ht strict
  have hg : gapAt m x ≤ 0 := by
    rw [gap_eq (by omega)]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hx)
  rw [ramp,max_eq_left hg,mul_zero,neg_zero,exp_zero]
  rwa [ha,Nat.cast_succ,Nat.cast_succ] at h₀

theorem transition (hm : 2 ≤ m) :
    ∃ ε C η L : ℝ, 0 < ε ∧ 0 < C ∧ 0 < η ∧ 0 < L ∧
      ∀ T : ℝ, 1 ≤ T → T ≤ theta m+ε → ∀ t ≥ L, ∀ strict : Bool,
        |exp (t*T)*worst (m+1) T t strict - (((m:ℝ)+1) + exp (-(t*max 0 (gapAt m T))))| ≤
          C * exp (-(t*η)) := by
  obtain ⟨δ,hd⟩ := zone hm
  obtain ⟨ε,hε,h⟩ := second_plateau hm
  have hs : theta m ≤ theta m+ε := le_add_of_nonneg_right hε.le
  obtain ⟨C,η,L,hC,hη,hL,h'⟩ := ((ramp_left hm hd).join
    (ramp_near hm hd)).join (ramp_right hm hs (h _ hs le_rfl))
  exact ⟨ε,C,η,L,hε,hC,hη,hL,h'⟩

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
