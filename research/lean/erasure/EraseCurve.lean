import EraseDensity
import EraseTensor

/-!
# Interpolation on a decreasing function
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

def level (z : ℝ) := exp (z-1) / 2

theorem level_pos (z : ℝ) : 0 < level z := half_pos (exp_pos _)

theorem level_le (hz : z ≤ 1) : level z ≤ 1/2 :=
  div_le_div_of_nonneg_right (exp_le_one_iff.mpr (by linarith)) (by norm_num)

theorem level_half (z : ℝ) : level (z/2) = level z * exp (-(z/2)) := by
  rw [level,level,div_mul_eq_mul_div,←exp_add]
  congr 2
  ring

def point (β z : ℝ) (h : Finset V → ℝ) (X : Finset V) :=
  exp (z*avg X β (fun Y => log (avg Y (level z) h)))

def curve (W : Finset V) (p : ℝ) (f : Finset V → ℝ) (β : ℝ) (h : Finset V → ℝ)
    (z : ℝ) := log (ex W p f (point β z h))

theorem point_pos (β z : ℝ) (h : Finset V → ℝ) (X : Finset V) : 0 < point β z h X :=
  exp_pos _

theorem curve_zero (hf : Density W p f) (β : ℝ) (h : Finset V → ℝ) :
    curve W p f β h 0 = 0 := by
  rw [curve,show point β 0 h = (fun _ => 1) by funext X; simp [point],hf.const,log_one]

theorem smooth_avg {A : ℝ → ℝ} {B : Finset V → ℝ → ℝ}
    (ha : DifferentiableAt ℝ A x) (hb : ∀ Y ⊆ W, DifferentiableAt ℝ (B Y) x) :
    DifferentiableAt ℝ (fun z => avg W (A z) (fun Y => B Y z)) x := by
  apply DifferentiableAt.fun_sum
  intro Y hy
  exact ((ha.pow _).mul (((differentiableAt_const (1:ℝ)).sub ha).pow _)).mul
    (hb Y (mem_powerset.mp hy))

theorem curve_smooth (hf : Density W p f) (hh : Good W h) (β : ℝ) :
    DifferentiableAt ℝ (curve W p f β h) 0 := by
  have hc : DifferentiableAt ℝ level 0 := by unfold level; fun_prop
  have hl : level 0 < 1 := lt_of_le_of_lt (level_le (by norm_num)) (by norm_num)
  unfold curve
  refine DifferentiableAt.log ?_ (hf.positive (g:=point β 0 h)
    (fun X _ _ => point_pos _ _ _ X)).ne'
  unfold ex point
  apply smooth_avg (A:=fun _ => p) (differentiableAt_const _)
  intro X hx
  refine (differentiableAt_const _).mul (DifferentiableAt.exp ?_)
  apply (differentiableAt_id (x:=(0:ℝ))).mul
  apply smooth_avg (A:=fun _ => β) (differentiableAt_const _)
  intro Y hy
  apply DifferentiableAt.log
  · exact smooth_avg (B:=fun Z _ => h Z) hc (fun Z _ => differentiableAt_const _)
  exact (avg_pos (level_pos 0) hl (hh.restrict (hy.trans hx)).1).ne'

end
end Flagship.Containers.Routing.Erasure
