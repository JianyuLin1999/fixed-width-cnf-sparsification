import HeavySmall
import EdgeWeighted

/-!
# Interpolating the rank-two bound below one unit of cover cost
-/
namespace Flagship.Containers.Routing.Precision.Heavy
open Finset Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H : Graph V} {W S E Y : Finset V}
variable {w : V → ℝ} {t T q a : ℝ} {r k : ℕ}
variable {A B C D : Finset V} {G : Graph V} {s M x : ℝ}

def blend (t : ℝ) (k : ℕ) (x : ℝ) := miss t k + (1-miss t k)*x

theorem blend_mono (ht : 0 ≤ t) (k : ℕ) (h : x ≤ a) :
    blend t k x ≤ blend t k a :=
  add_le_add_right (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (miss_unit ht k))) _

theorem blend_add (t : ℝ) (k r : ℕ) :
    blend t k (miss t r) = miss t (k+r) := by
  unfold blend miss
  rw [pow_add]
  ring

theorem blend_power (ht : 0 ≤ t) (k : ℕ) (hx : 0 ≤ x) (hT : 0 ≤ T) (hu : T ≤ 1) :
    blend t k (x^T) ≤ (blend t k x)^T := by
  have h := (Real.concaveOn_rpow hT hu).2 (Set.mem_Ici.mpr zero_le_one)
    (Set.mem_Ici.mpr hx) (miss_nonneg ht k) (sub_nonneg.mpr (miss_unit ht k)) (by ring)
  simpa only [blend,smul_eq_mul,one_rpow,mul_one] using h

theorem singleton_factor (hs : 0 ≤ s) (hT : 0 ≤ T) (hu : T ≤ 1) (hM : T ≤ M) :
    exp (-s) + (1-exp (-s))*exp (-(s*M)) ≤ (miss s 2)^T := by
  have h₀ := exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  have h₁ := exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hM hs))
  refine le_trans (add_le_add_right
    (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr h₀)) _) ?_
  have hh := blend_power hs 1 (miss_nonneg hs 1) hT hu
  rw [blend_add] at hh
  have he : miss s 1 = exp (-s) := by simp [miss]
  rw [blend,he,rpow_def_of_pos (exp_pos _),log_exp,neg_mul] at hh
  exact hh

theorem pair_bound (hs : 0 ≤ s) (hw : ∀ v, 0 < w v)
    (hG : ranked G D 2) (hc : Costly G w T) : survive G D w s ≤ (miss s 2)^T := by
  have h := Dyad.Exact.independent hG hw hs (fun J hj => hc J (to_hits hj))
  rw [←law_formula] at h
  have he : 2*exp (-s)-exp (-(2*s)) = miss s 2 := by
    rw [show -(2*s) = -s + -s by ring,exp_add,miss]
    ring
  rwa [he] at h

theorem pair_product (hs : 0 ≤ s) (hw : ∀ v, 0 < w v) (hG : ranked G D 2)
    (hT : 0 ≤ T) (hu : T ≤ 1) (hm : 0 ≤ M) (hc : Costly G w (T-M)) :
    survive G D w s * (exp (-s)+(1-exp (-s))*exp (-(s*M))) ≤ (miss s 2)^T := by
  let a := min T M
  have ha : 0 ≤ a := le_min hT hm
  have hc' : Costly G w (T-a) := by
    rcases le_total T M with h|h
    · rw [show a = T from min_eq_left h,sub_self]
      exact zero_cost hw G
    rwa [show a = M from min_eq_right h]
  have hp := miss_pos hs (show 1 ≤ 2 by decide)
  have h := mul_le_mul (pair_bound hs hw hG hc')
    (singleton_factor hs ha ((min_le_left _ _).trans hu) (min_le_right _ _))
    (add_nonneg (exp_nonneg _) (mul_nonneg
      (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hs))) (exp_nonneg _)))
    (rpow_nonneg hp.le _)
  rwa [←rpow_add hp,sub_add_cancel] at h

end
end Flagship.Containers.Routing.Precision.Heavy
