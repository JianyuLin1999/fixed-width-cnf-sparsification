import ConfidenceSplit
import ConfidenceWindow

/-!
# Removing the loss on the main exponent
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}

theorem amplify (hr : ranked H W k) (hw : ∀ v, 0 < w v) (hc : Costly H w T)
    (ht : 0 ≤ t) (hb : 1 ≤ b) (hx : t ≤ x*b^2)
    (hp : Envelope W w k t b x) :
    survive H W w t ≤ Real.exp (-(t*T)) + Real.exp (-x) := by
  obtain ⟨G,hg,ho⟩ := optimum hr.base (fun v => mul_pos (show 0 < b by linarith) (hw v))
  let S := sites G W
  let s := ∑ v ∈ S, w v
  let a := Fragments.price w (G \ singles S)
  have hh : T ≤ s+a := by
    have he := sum_sdiff (sites_sub G W) (f:=fun E => ∏ v ∈ E, w v)
    have hu := hc _ (to_hits hg)
    unfold s a S
    rw [←sites_price]
    unfold Fragments.price at *
    linarith
  apply le_trans (split_bound hr hw ht hb hp hg ho s rfl a rfl)
  rcases le_total (b^2*a) 1 with h|h
  · rw [min_eq_left h]
    apply add_le_add
    · rw [←Real.exp_add]
      exact Real.exp_le_exp.mpr (by
        have h₀ : 0 ≤ a := nn hw _
        linarith [mul_le_mul_of_nonneg_left hh ht,mul_le_mul_of_nonneg_right hx h₀])
    exact mul_le_of_le_one_left (Real.exp_pos _).le (sub_le_self _ (Real.exp_pos _).le)
  rw [min_eq_right h,mul_one,←add_mul,add_sub_cancel,one_mul]
  exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem long_run (hr : ranked H W k) (hw : ∀ v, 0 < w v) (hc : Costly H w T)
    (hk : 1 ≤ k) (ht : 9*(k:ℝ) ≤ t) :
    survive H W w t ≤ Real.exp (-(t*T)) + Real.exp (-(25/49*t)) := by
  have ht₀ : 0 ≤ t := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  apply amplify hr hw hc ht₀ (b:=7/5) (by norm_num) (by linarith)
  intro U _ A hA y hy _ hc'
  rw [←rescale U A w t (b:=7/5) (by norm_num)]
  have h := seven hA (fun v => mul_pos (show (0:ℝ) < 7/5 by norm_num) (hw v))
    hc' hk (t:=t/(7/5)) (by linarith) hy
  convert h using 2
  ring

theorem large_time (hr : ranked H W k) (hw : ∀ v, 0 < w v) (hc : Costly H w T)
    (hk : 1 ≤ k) (ht : 9*(k:ℝ) ≤ t) (hu : T ≤ 1/2) :
    survive H W w t ≤ Real.exp (-(t*T)+1) := by
  have ht₀ : 0 ≤ t := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  apply le_trans (long_run hr hw hc hk ht)
  have hh : Real.exp (-(25/49*t)) ≤ Real.exp (-(t*T)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  rw [Real.exp_add]
  nlinarith [Real.exp_one_gt_d9,Real.exp_pos (-(t*T))]

end
end Flagship.Containers.Routing.Precision
