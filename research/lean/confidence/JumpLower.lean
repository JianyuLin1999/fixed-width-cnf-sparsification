import JumpLeaves
import SpectrumLower
import SpectrumFinite

/-!
# A matching moving lower bound in every rank above two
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
theorem model_sum (m : ℕ) (T t : ℝ) :
    (∑ i : Fin (m+2), exp (-(t*∑ v ∈ leaf i, modelWeight m T v))) =
      ((m:ℝ)+1)*exp (-(t*T)) + exp (-(t*(T+gapAt m T))) := by
  have h₀ := mem_univ (0:Fin (m+1)).succ
  rw [←sum_erase_add _ _ h₀,model_leaf,if_pos rfl]
  congr 1
  calc
    _ = ∑ _i ∈ univ.erase (0:Fin (m+1)).succ, exp (-(t*T)) := by
      refine sum_congr rfl (fun i hi => ?_)
      rw [model_leaf,if_neg (mem_erase.mp hi).1]
    _ = _ := by rw [sum_const,card_erase_of_mem h₀,card_univ,Fintype.card_fin,nsmul_eq_mul]
                simp

theorem model_union (h : Zone m δ) (hm : 2 ≤ m) (hl : theta m-δ ≤ T) (hu : T ≤ theta m)
    (ht : 0 ≤ t) :
    ((m:ℝ)+1)*exp (-(t*T)) + exp (-(t*(T+gapAt m T))) ≤
      survive (teeth (m+1)) univ (modelWeight m T) t + ((m:ℝ)+2)^2 * exp (-(t*(T+1/4))) := by
  have hw (v) := (model_pos h hm hl hu v).le
  have hc (i : Fin (m+2)) := (leaf_pure (leaf_total (by omega : 1 ≤ m)) i).2.2
  have hf (i : Fin (m+2)) : T ≤ ∑ v ∈ leaf i, modelWeight m T v := by
    rw [model_leaf]
    split
    · rw [gap_eq (by omega)]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hu))
    exact le_rfl
  have hs := varying_events hw ht leaf hc hf (model_distance h hm hl hu)
  rw [model_sum] at hs
  push_cast at hs
  rwa [show (m:ℝ)+1+1=(m:ℝ)+2 by ring] at hs

theorem jump_lower (h : Zone m δ) (hm : 2 ≤ m) (hl : theta m-δ ≤ T) (hu : T ≤ theta m)
    (ht : 0 < t) (strict : Bool) :
    ((m:ℝ)+1)+exp (-(t*gapAt m T)) ≤
      exp (t*T)*worst (m+1) T t strict + ((m:ℝ)+2)^2*exp (-(t/4)) := by
  have hw (v) := (model_pos h hm hl hu v).le
  have h₀ := embed_all hw (teeth_rank (m+1)) (model_cost h hm hl hu) ht
    (by linarith [h.interior hm]) strict
  have hh := mul_le_mul_of_nonneg_left ((model_union h hm hl hu ht.le).trans
    (add_le_add h₀ le_rfl)) (exp_pos (t*T)).le
  rw [mul_add,mul_left_comm (exp (t*T)) ((m:ℝ)+1),←exp_add,add_neg_cancel,exp_zero,mul_one,
    ←exp_add,mul_add (exp (t*T)),mul_left_comm (exp (t*T)) (((m:ℝ)+2)^2),←exp_add] at hh
  rwa [show t*T+ -(t*(T+gapAt m T)) = -(t*gapAt m T) by ring,
    show t*T+ -(t*(T+1/4)) = -(t/4) by ring] at hh

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
