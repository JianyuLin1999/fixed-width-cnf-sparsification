import SpectrumZero
import PeakOverlap

/-!
# The complete transversal lower bound with exact overlap factor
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

open Filter Topology

theorem box_lower (ht : 0 < t) (hT : 0 ≤ T) (hu : T ≤ 1) (i : ℕ) (strict : Bool) :
    1-(1-exp (-(t*T)))*(1-exp (-t))^i ≤ worst (i+1) T t strict := by
  rcases hT.eq_or_lt with hT|hT
  · subst T
    simp [zero_worst (Nat.succ_pos _) ht]
  rw [conventions (Nat.succ_pos _) hT ht strict false]
  let f (x : ℝ) := 1-(1-exp (-(t*T+x)))*(1-exp (-(t+x)))^i
  have h : Continuous f := by unfold f; fun_prop
  have := nhdsWithin_Ioi_neBot (le_refl (0:ℝ))
  have hf := h.continuousWithinAt (x:=0) (s:=Set.Ioi 0) |>.tendsto
  simp only [f,add_zero] at hf
  refine le_of_tendsto hf ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  obtain ⟨W,H,q,hq,hp,hr,hc,_,he⟩ := approach ht (show 0 < x from hx) hT.le hu i
  have hm : coin W (t*q) (okay H) ∈ outcomes (i+1) T t false :=
    ⟨W,H,t*q,q,hq,(mul_pos ht hq).le,hp.le,mul_div_cancel_right₀ _ hq.ne',
      hr,hc,by simp,rfl⟩
  exact le_trans (by linarith only [he]) (le_csSup (bounded _ _ _ _) hm)

theorem second_lower (ht : 0 < t) (hT : 0 ≤ T) (hu : T ≤ 1) (i : ℕ) (strict : Bool) :
    exp (-(t*T)) + (1-exp (-(t*T)))*exp (-t)*(i - (i:ℝ)^2/2 * exp (-t)) ≤
      worst (i+1) T t strict := by
  have h₁ := independent_blocks (le_refl (0:ℝ)) zero_le_one
    (exp_pos (-t)).le (exp_le_one_iff.mpr (by linarith)) i
  simp only [sub_zero,zero_mul,add_zero] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1-exp (-(t*T)) from
    sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.le hT))))
  exact le_trans (by linarith only [h₂]) (box_lower ht hT hu i strict)

end
end Flagship.Containers.Routing.Precision.Spectrum
