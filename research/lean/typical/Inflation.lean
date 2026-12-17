import SurvivalPrice
import LightReserve

/-!
# Controlling inflation after replacing the forbidden family
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}


def slope (r : ℕ) : ℝ := 4*2^r*r
def adjust (r : ℕ) : ℝ := (r+1:ℝ)*2^r*slope r
def tolerance (h : ℕ) (a : ℝ) :=
  min (fraction h a) (1/(1+surcharge h (fraction h a)+slope (2*h)))
def loss (h : ℕ) (a : ℝ) := surcharge h (fraction h a) + 2 * adjust (2*h)

theorem slope_nn (r : ℕ) : 0 ≤ slope r := by unfold slope; positivity
theorem adjust_nn (r : ℕ) : 0 ≤ adjust r := by unfold adjust slope; positivity

theorem tolerance_pos (h : ℕ) (ha : 0 < a) : 0 < tolerance h a := by
  have hp := fraction_pos h ha
  have := surcharge_nn h hp
  have := slope_nn (2*h)
  unfold tolerance
  positivity

theorem loss_nn (h : ℕ) (ha : 0 < a) : 0 ≤ loss h a :=
  add_nonneg (surcharge_nn h (fraction_pos h ha)) (mul_nonneg (by norm_num) (adjust_nn _))

theorem adjust_power (hj : 1 ≤ j) (hz : 0 ≤ z) (hb : z ≤ 2*M)
    (hm : slope r * ((M+1)/j) ≤ 1) :
    relative r j z ≤ 1/2 ∧
    slacken r j z ^ (r+1) ≤ 1 + adjust r * ((M+1)/j) := by
  have hj' : 0 < (j:ℝ) := by positivity
  have hp : 0 ≤ relative r j z := by unfold relative; positivity
  have hr : 2*relative r j z ≤ slope r * ((M+1)/j) := by
    unfold relative slope
    rw [←mul_div_assoc,←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hj'.le
    calc
      _ ≤ 2*(2^(r:ℕ)*(r:ℝ)*(2*(M+1))) := by
        gcongr
        linarith
      _ = _ := by ring
  have hr' : relative r j z ≤ 1/2 := by linarith
  refine ⟨hr', ?_⟩
  have ho : 1 ≤ slacken r j z := by unfold slacken; linarith
  have hs : slacken r j z ≤ 2 := by unfold slacken; linarith
  have he : slacken r j z - 1 ≤ slope r * ((M+1)/j) := by unfold slacken; linarith
  have hk := (between_powers zero_le_one ho r).2
  rw [one_pow] at hk
  rw [add_comm (1:ℝ),←sub_le_iff_le_add]
  refine hk.trans ?_
  rw [adjust,mul_assoc _ (slope _)]
  gcongr

theorem small_budget (hj : 1 ≤ j) (ha : 0 < a) (hp : 0 ≤ M)
    (hm : M+1 ≤ tolerance h a * j) :
    M ≤ fraction h a * j ∧ extraCost h j (fraction h a) M ≤ M ∧
    slope (2*h) * ((M+1)/j) ≤ 1 := by
  have hj' : 0 < (j:ℝ) := by positivity
  have hh := (div_le_iff₀ hj').mpr hm
  obtain ⟨hu,hv⟩ := le_min_iff.mp hh
  have hs := slope_nn (2*h)
  have hx := surcharge_nn h (fraction_pos h ha)
  have ht := (le_div_iff₀ (by positivity)).mp hv
  have hg : 0 ≤ (M+1)/(j:ℝ) := by positivity
  have he : surcharge h (fraction h a) * ((M+1)/j) ≤ 1 := by
    nlinarith only [ht,hg,mul_nonneg hs hg]
  refine ⟨(by linarith only [(div_le_iff₀ hj').mp hu]),?_,?_⟩
  · unfold extraCost
    calc
      _ = surcharge h (fraction h a) * ((M+1)/j) * M := by ring
      _ ≤ M := mul_le_of_le_one_left hp he
  · nlinarith only [ht,hg,mul_nonneg hx hg]

end
end Typical.Survival
