import KeepStarValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The limit of the ratios for stars with equal odds
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

open Filter Topology

theorem share_small (t : ℝ) : Tendsto (share t) atTop (𝓝 0) :=
  (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop).const_div_atTop t

theorem share_total (t : ℝ) (n : ℕ) : ((n:ℝ)+1) * share t n = t := by
  unfold share
  field_simp

theorem leaves_total (t : ℝ) : Tendsto (fun n : ℕ => n * share t n) atTop (𝓝 t) := by
  have h := (tendsto_const_nhds (x:=t)).sub (share_small t)
  rw [sub_zero] at h
  exact h.congr' (Eventually.of_forall fun n => by linarith only [share_total t n])

theorem star_power (ht : 0 < t) :
    Tendsto (fun n : ℕ => (1+share t n)^n) atTop (𝓝 (Real.exp t)) := by
  have h₁ := (Real.tendsto_one_add_div_pow_exp t).comp (tendsto_add_atTop_nat 1)
  have h₂ := (tendsto_const_nhds (x:=(1:ℝ))).add (share_small t)
  have h := h₁.div h₂ (by norm_num)
  rw [add_zero,div_one] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  have hp : 0 < 1+share t n := by unfold share; positivity
  simp only [Pi.div_apply,Function.comp_apply,Nat.cast_add,Nat.cast_one]
  change (1+share t n)^(n+1) / (1+share t n) = _
  rw [pow_succ,mul_div_cancel_right₀ _ hp.ne']

theorem star_denominator (t : ℝ) :
    Tendsto (fun n : ℕ => (n.choose 2:ℝ) * (share t n)^2) atTop (𝓝 (t^2/2)) := by
  have h := ((leaves_total t).mul ((leaves_total t).sub (share_small t))).div_const 2
  rw [sub_zero,←pow_two] at h
  exact h.congr' (Eventually.of_forall fun n => by dsimp only; rw [Nat.cast_choose_two ℝ]; ring)

theorem star_limit (ht : 0 < t) : Tendsto (ratio t) atTop (𝓝 (envelope t)) := by
  have h := (((star_power ht).sub_const 1).sub (leaves_total t)).div
    (star_denominator t) (by positivity)
  have he : (Real.exp t - 1 - t) / (t^2 / 2) = envelope t := by
    rw [div_div_eq_mul_div,envelope,mul_comm]
  rw [he] at h
  exact h

end
end Flagship.Containers.Routing.Persistence
