import WindowConverse

/-!
# Geometry of the first integer window

Parameterize the cost by C s² with C = exp(-2 log(2)/b). The lower
endpoint is s = 1/(2 sqrt C). The paired interval ends at min(1,p s),
where p = max(1,sqrt(4C-3/4)). This makes the inverse explicit.
-/
namespace Typical.FirstWindow
open Finset Extensions Signal Induced Blocks Packing Profile Filter Links Face
open scoped Classical Topology
noncomputable section
variable {b x y ρ d : ℝ}

def floorX (b : ℝ) := 1/(2*mask b)
def factor (b : ℝ) := max 1 (Real.sqrt (4*cap b-3/4))
def last (b x : ℝ) := min 1 (factor b*x)
def demand (b x : ℝ) := need x (last b x)
def residual (b ρ : ℝ) := max (floorX b) (max (2*(1-ρ)/(1+factor b)) (1-2*ρ))
def value (b ρ : ℝ) := cap b * residual b ρ ^ 2

theorem mask_lower (hb : 1 ≤ b) : 1/2 ≤ mask b := by
  have hp : 0 < b := by linarith
  rw [mask,show (1:ℝ)/2 = Real.exp (-Real.log 2) by
    rw [one_div,Real.exp_neg,Real.exp_log (by norm_num)],Real.exp_le_exp,le_div_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right hb log2_pos.le]

theorem cap_upper (hb : 1 ≤ b) (hb' : b ≤ 2) : cap b ≤ 1/2 := by
  have hp : 0 < b := by linarith
  rw [cap_coefficient,coefficient_zero,show (1:ℝ)/2 = Real.exp (-Real.log 2) by
    rw [one_div,Real.exp_neg,Real.exp_log (by norm_num)],Real.exp_le_exp]
  have h : Real.log 2 ≤ Real.log 2 / b * 2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    exact mul_le_mul_of_nonneg_left hb' log2_pos.le
  linarith

theorem floor_pos (b : ℝ) : 0 < floorX b := one_div_pos.mpr (mul_pos (by norm_num) (mask_pos _))

theorem floor_le (hb : 1 ≤ b) : floorX b ≤ 1 := by
  rw [floorX,div_le_iff₀ (mul_pos (by norm_num) (mask_pos _))]
  linarith [mask_lower hb]

theorem floor_value (b : ℝ) : cap b * floorX b ^ 2 = 1/4 := by
  have h := mask_pos b
  rw [floorX,cap]
  field_simp
  ring

theorem factor_ge (b : ℝ) : 1 ≤ factor b := le_max_left _ _

theorem last_ge (b : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) : x ≤ last b x :=
  le_min hx' (le_mul_of_one_le_left hx (factor_ge b))

theorem last_le (b x : ℝ) : last b x ≤ 1 := min_le_left _ _

theorem last_mono (b : ℝ) : Monotone (last b) := fun _ _ h =>
  min_le_min le_rfl (mul_le_mul_of_nonneg_left h (zero_le_one.trans (factor_ge b)))

theorem demand_strict (b : ℝ) : StrictAnti (demand b) := by
  intro x y h
  unfold demand need
  linarith only [h,last_mono b h.le]

theorem inverse (b x ρ : ℝ) :
    residual b ρ ≤ x ↔ floorX b ≤ x ∧ demand b x ≤ ρ := by
  have hp : 0 < 1+factor b := by linarith [factor_ge b]
  rw [residual,max_le_iff,max_le_iff,div_le_iff₀ hp,demand,need,last]
  apply and_congr_right
  intro _
  rcases le_total 1 (factor b*x) with h|h
  · rw [min_eq_left h]
    constructor
    · rintro ⟨_,h'⟩
      linarith
    intro h'
    constructor <;> linarith
  rw [min_eq_right h]
  constructor
  · rintro ⟨h',_⟩
    linarith
  intro h'
  constructor <;> linarith

theorem feasible_residual (b ρ : ℝ) : floorX b ≤ residual b ρ ∧ demand b (residual b ρ) ≤ ρ :=
  (inverse _ _ _).mp le_rfl

theorem residual_pos (b ρ : ℝ) : 0 < residual b ρ :=
  (floor_pos b).trans_le (feasible_residual b ρ).1

theorem residual_le (hb : 1 ≤ b) (hρ : 0 ≤ ρ) : residual b ρ ≤ 1 := by
  apply (inverse _ _ _).mpr
  have he := (last_ge b zero_le_one le_rfl).antisymm (last_le b 1)
  rw [demand,he.symm,need]
  exact ⟨floor_le hb,by linarith⟩

theorem residual_below (hx : floorX b ≤ x) (h : x < residual b ρ) : ρ < demand b x :=
  lt_of_not_ge fun hh => h.not_ge ((inverse _ _ _).mpr ⟨hx,hh⟩)

theorem quarter_le (hx : floorX b ≤ x) : 1/4 ≤ cap b * x^2 := by
  rw [← floor_value b]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (floor_pos b).le hx 2) (cap_pos _).le

theorem value_bounds (hb : 1 ≤ b) (hb' : b ≤ 2) (hρ : 0 ≤ ρ) :
    1/4 ≤ value b ρ ∧ value b ρ ≤ 1/2 := by
  refine ⟨quarter_le (feasible_residual _ _).1,?_⟩
  exact (mul_le_of_le_one_right (cap_pos b).le
    (pow_le_one₀ (residual_pos b ρ).le (residual_le hb hρ))).trans (cap_upper hb hb')

end
end Typical.FirstWindow
