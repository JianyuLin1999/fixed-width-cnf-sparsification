import DyadLast
import DyadObstruction

/-!
# A line of slope slightly greater than one
-/
namespace Flagship.Containers.Routing.Precision.Dyad
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}
variable {σ θ η ρ θ₀ B₁ U₀ α₀ b₀ x₀ : ℝ} {y₀ : V}
open Real

def fee (M z t : ℝ) := log 2 + 4*z + (M^4-t)*(1/M^2)
def tariff (M z t : ℝ) := t - fee M z t

theorem fee_floor (ht : t ≤ M^4) (z : ℝ) :
    log 2 + 4*z ≤ fee M z t := le_add_of_nonneg_right <|
  mul_nonneg (sub_nonneg.mpr ht) (by positivity)

theorem slope_line (M z t : ℝ) : HasDerivAt (tariff M z) (1+1/M^2) t := by
  have ht := hasDerivAt_id' t
  have hv := ht.sub ((((ht.const_sub (M^4)).mul_const (1/M^2))).const_add (log 2 + 4*z))
  rw [neg_one_mul, sub_neg_eq_add] at hv
  exact hv

theorem initial (hr : ranked H W 2) (hw : ∀ v, 0 < w v)
    (hm : 100 ≤ M) (hz : 0 < z) (hc : Costly H w T) (hT : 0 ≤ T) :
    tariff M z (M^4/2) * T ≤ Dloss H W w (M^4/2) := by
  have hm' : 0 < M := by linarith
  obtain ⟨ha,hb⟩ := scale_aux (t:=M^4/2) hm le_rfl
  have hp : 0 < M^4/2 := by linarith
  have hh := integrated hr hw hc (by decide) (t:=M^4/2) (by norm_num; linarith)
  norm_num [curve] at hh
  have hd := log_le_log hp (show M^4/2 ≤ M^4 by linarith)
  rw [log_pow] at hd
  norm_num at hd
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hT) hh
  unfold tariff fee
  rw [show (M^4-M^4/2)*(1/M^2)=M^2/2 by field_simp; ring]
  nlinarith [log_le_sub_one_of_pos hm',log_two_gt_d9]

end
end Flagship.Containers.Routing.Precision.Dyad
