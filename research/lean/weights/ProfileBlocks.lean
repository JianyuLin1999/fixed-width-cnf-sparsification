import QuotaProductLaw
import CloneCube

/-!
# Evaluation of weighted laws on a product
-/
namespace Flagship.Containers.Routing.Profile
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}

omit [DecidableEq V] in
theorem fixed (W : Finset V) (w : V → ℝ) (t c : ℝ) :
    mean W w t (fun _ => c) = c := by
  have hm : (∑ X ∈ W.powerset, line w t X) = Real.exp (t * ∑ v ∈ W, w v) := by
    rw [mul_sum,Real.exp_sum]
    simp only [line,←prod_one_add,odds_one]
  rw [mean,←sum_mul,hm,Real.exp_neg,←mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

omit [DecidableEq V] in
theorem constant_weight (W : Finset V) (a t : ℝ) (f : Finset V → ℝ) :
    mean W (fun _ => a) t f = law W (t*a) f := by
  rw [law,op,mean,sum_const,nsmul_eq_mul,←Real.exp_nat_mul,Real.exp_neg,div_eq_mul_inv]
  simp only [line,prod_const]
  rw [show t*(W.card*a)=W.card*(t*a) by ring,mul_comm]

theorem blocks (hd : Disjoint W U) (w : V → ℝ) (t : ℝ) (f : Finset V → ℝ) :
    mean (W ∪ U) w t f =
      mean W w t (fun X => mean U w t (fun Y => f (X ∪ Y))) := by
  simp only [mean,sum_union hd,mul_add,neg_add,Real.exp_add,split_cube hd,mul_sum]
  apply sum_congr rfl
  intro X hx
  apply sum_congr rfl
  intro Y hy
  unfold line
  rw [prod_union (hd.mono (mem_powerset.mp hx) (mem_powerset.mp hy))]
  ring

theorem missing (h : S ⊆ W) (w : V → ℝ) (t : ℝ) :
    mean W w t (fun X => if Disjoint S X then 1 else 0) =
      Real.exp (-(t * ∑ v ∈ S, w v)) := by
  have hd : Disjoint S (W \ S) := disjoint_sdiff_self_right
  conv_lhs => rw [←union_sdiff_of_subset h,blocks hd]
  have hr : ∀ X ⊆ S, mean (W \ S) w t (fun Y => if Disjoint S (X ∪ Y) then 1 else 0) =
      if X = ∅ then 1 else 0 := by
    intro X hx
    rw [←fixed (W \ S) w t (if X = ∅ then 1 else 0)]
    apply same _ w t
    intro Y hy
    have hh : Disjoint S X ↔ X = ∅ := by
      rw [disjoint_iff_inter_eq_empty,inter_eq_right.mpr hx]
    simp only [disjoint_union_right,hh,and_iff_left (hd.mono_right hy)]
  rw [same hr w t,mean]
  simp [line]

end
end Flagship.Containers.Routing.Profile
