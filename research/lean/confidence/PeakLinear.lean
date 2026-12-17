import PeakHorizon

/-!
# Charging the slope only in proportion to the cap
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
variable {γ ρ θ ξ η ζ μ σ : ℝ}

def scaled (h : ℕ) (M : ℝ) := margin h - (1-M)*(4*h)

theorem scaled_min (hh : 12 ≤ h) (hm : 1/2 ≤ M) : 2*h+13 ≤ scaled h M := by
  unfold scaled
  have hs : 4*(h:ℝ)+13 ≤ margin h := by
    unfold margin
    have hf : (768*(h:ℝ)+1544)/2^h ≤ 3 := by
      rw [div_le_iff₀ (by positivity)]
      induction h,hh using Nat.le_induction with
      | base => norm_num
      | succ h hh hi =>
        rw [pow_succ,Nat.cast_succ]
        linarith [Nat.cast_nonneg (α:=ℝ) h]
    linarith [offset_min]
  linarith [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℝ) h)]

theorem scaled_tax (hh : 12 ≤ h) (hm : M ≤ 1) (ht : 0 ≤ t) (hu : t ≤ horizonCut h) :
    Real.exp (interval h*M) * (Real.exp (scaled (h-1) M - scaled h M) +
        t*((2:ℝ)^(2^h)/(interval h)^(2^(h-1)+1))) ≤ 1 := by
  have ha := (interval_bounds hh).1
  have hp : 0 < interval h := by linarith
  refine le_trans ?_ (interval_tax hh hu)
  rw [mul_add,mul_add,←Real.exp_add,←Real.exp_add]
  apply add_le_add
  · apply Real.exp_le_exp.mpr
    unfold scaled
    rw [Nat.cast_sub (by omega : 1 ≤ h),Nat.cast_one]
    linarith [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hm)]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm hp.le)) (by positivity)

theorem extended (hw : ∀ v, 0 < w v) (hh : 12 ≤ h) (hm : 1/2 ≤ M) (hm' : M ≤ 1) (ht : horizonCut h ≤ t) :
    Valid W w (2^h) M (scaled h M) t := by
  have hd := post_horizon hh ht
  have hi := scaled_min hh hm
  have hv : (12:ℝ) ≤ h := by exact_mod_cast hh
  intro H hr T hT hu hc
  rcases le_total T (1/2) with hp|hp
  · apply le_trans (climb hw (h:=h) (by omega) hd.tp.le H hr T hT hp hc)
    unfold burden
    exact Real.exp_le_exp.mpr (by linarith [show 0 ≤ (12*(h:ℝ)+32)/2^h by positivity])
  apply (boundary hd hr hw hc hp (hu.trans hm')).trans
  rw [sub_eq_add_neg,Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  push_cast
  have hu' : 1+8*((2:ℝ)^(h+6))⁻¹^2 ≤ 2 := by
    linarith [hd.small_pow (i:=2) (by decide)]
  refine (mul_le_mul (two_power h) hu' (by positivity) (Real.exp_pos _).le).trans ?_
  apply (mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9])
    (Real.exp_pos _).le).trans
  rw [←Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

end
end Flagship.Containers.Routing.Precision
