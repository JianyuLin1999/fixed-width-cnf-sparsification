import ProfileEstimate

/-!
# A pointwise lower bound with the first two terms
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open Profile (factor gradient)
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}

theorem halves (hx : 0 ≤ x) : (1 - x/2)*(Real.exp x-1) ≤ x := by
  let f (y : ℝ) := 2+y - (2-y)*Real.exp y
  have hh : Monotone f := by
    apply monotone_of_hasDerivAt_nonneg (f':=fun y => 1-(1-y)*Real.exp y)
    · intro y
      exact (((hasDerivAt_id' y).const_add 2).sub
        (((hasDerivAt_id' y).const_sub 2).fun_mul (Real.hasDerivAt_exp y))).congr_deriv (by ring)
    intro y
    have h := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg y)
      (Real.exp_pos y).le
    rw [←Real.exp_add,neg_add_cancel,Real.exp_zero] at h
    simpa using sub_nonneg.mpr h
  have h := hh hx
  unfold f at h
  rw [Real.exp_zero] at h
  linarith

theorem tangent (hr : ranked H W k) (ht : 0 < t)
    (hw : ∀ v ∈ W, 0 < w v) (hz : Z ⊆ W) :
    (1-(k:ℝ)/2/t) * multi H w t Z ≤ gradient H w t Z := by
  have hp (v) (hv : v ∈ core H Z) :=
    first_degree ht (hw v (hz (mem_filter.mp hv).1))
  have hn : 0 ≤ gradient H w t Z := sum_nonneg fun v hv => (hp v hv).1
  have hh : gradient H w t Z ≤ k/t := by
    refine (sum_le_sum (s:=core H Z) fun v hv => (hp v hv).2).trans ?_
    rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (size_core hr Z)) ht.le
  have hm : 0 ≤ multi H w t Z := by
    refine sum_nonneg fun F hf => prod_nonneg fun v hv => ?_
    exact (hp _ (mem_powerset.mp (mem_erase.mp hf).2 hv)).1
  by_cases h : 1-(k:ℝ)/2/t ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg h hm).trans hn
  have he : 1 + multi H w t Z ≤ Real.exp (gradient H w t Z) := by
    rw [multi,Profile.gradient,Real.exp_sum]
    have hb := add_sum_erase (core H Z).powerset
      (fun F => ∏ v ∈ F, Profile.factor w t v) (by simp : ∅ ∈ (core H Z).powerset)
    rw [prod_empty,←prod_one_add] at hb
    rw [hb]
    exact prod_le_prod (fun v hv => by linarith [(hp v hv).1])
      (fun v _ => by linarith [Real.add_one_le_exp (Profile.factor w t v)])
  apply le_trans _ (halves hn)
  exact mul_le_mul (by rw [div_right_comm];linarith) (by linarith) hm
    (by rw [div_right_comm] at h;linarith)

end
end Flagship.Containers.Routing.Precision
