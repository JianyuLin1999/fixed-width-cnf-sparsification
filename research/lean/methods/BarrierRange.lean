import BarrierFibers

/-!
# Parameter and odds bounds for the two-block construction
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}

omit [DecidableEq V]

structure Params (W D : Finset V) (k s : ℕ) (p t : ℝ) : Prop where
  sep : Disjoint W D
  step : s+2 ≤ k
  hp : 0 < p
  ht : 3*p/4 ≤ t
  top : t ≤ p
  unit : p ≤ 1

theorem Params.early (g : Params W D k s p t) : p/4 ≤ t := by linarith [g.hp,g.ht]

theorem Params.positive (g : Params W D k s p t) : 0 < t := by linarith [g.hp,g.ht]

theorem small_odds (ht : 0 ≤ t) (ht' : t ≤ 1) : odds t ≤ 3*t := by
  have hh : 1-t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  rw [Real.exp_neg,←one_div,le_div_iff₀ (by positivity)] at hh
  have hm : Real.exp t ≤ 3 := (Real.exp_le_exp.mpr ht').trans
    (by linarith [Real.exp_one_lt_d9])
  rw [odds]
  linarith [mul_le_mul_of_nonneg_right hm ht]

theorem short_odds (ht : 0 ≤ t) (ht' : t ≤ 1/2) : odds t ≤ 2*t := by
  have hh := Real.exp_bound_div_one_sub_of_interval ht (by linarith)
  rw [le_div_iff₀ (by linarith)] at hh
  rw [odds]
  exact le_of_mul_le_mul_right (by nlinarith) (by linarith : 0 < 1-t)

theorem Params.odds_order (g : Params W D k s p t) : odds (p/4) ≤ odds t := by
  exact sub_le_sub (Real.exp_le_exp.mpr g.early) le_rfl

theorem Params.force (g : Params W D k s p t) (hi : i ≤ k) :
    odds t ^ i ≤ (12:ℝ)^k * odds (p/4)^i := by
  have h₁ := small_odds g.positive.le (g.top.trans g.unit)
  have h₂ : p/4 ≤ odds (p/4) := by rw [odds];linarith [Real.add_one_le_exp (p/4)]
  have h₃ := odds_nonneg g.positive.le
  have h₄ := odds_nonneg (by linarith [g.hp] : (0:ℝ) ≤ p/4)
  calc
    _ ≤ (12 * odds (p/4))^i := pow_le_pow_left₀ h₃ (by linarith [g.top]) i
    _ = _ := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (by positivity)

end
end Flagship.Containers.Routing.RatioBound.Barrier
