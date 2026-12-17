import WiredObstruction

/-!
# Keeping the physical incidence count within its nominal budget
-/
namespace Robust
open Finset
open scoped Classical
noncomputable section
variable {ρ t w x y : ℝ} {D : ℕ}

variable {X Y L R : Type} {P : Side X L} {Q : Side Y R} {q q' m a b : ℝ} {u : Test}

theorem Side.Base.weight_mono (h : P.Base m) (hm : 0 ≤ m) (hq : q' ≤ q)
    {x : X} (hx : x ∈ P.base) :
    P.weight q' m x ≤ P.weight q m x :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hm)
    (sub_nonneg.mpr (h.cap x hx)))

theorem Side.Regular.reduce (h : P.Regular q m a) (hm : 0 ≤ m) (hq : q' ≤ q) :
    P.Regular q' m a := by
  refine ⟨h.toBase,(sum_le_sum fun _ hx => h.weight_mono hm hq hx).trans h.total,?_⟩
  intro y hy
  refine (sum_le_sum fun x hx => ?_).trans (h.moment y hy)
  exact mul_le_mul (h.weight_mono hm hq hx)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hm)
      (hits_nn _ _))) (Real.exp_pos _).le (Real.exp_pos _).le

variable [Fintype L] [Fintype R]

theorem Local.reduce (h : Local P Q q m a b u) (hm : 0 ≤ m) (hq : q' ≤ q) :
    Local P Q q' m a b u := by
  refine ⟨h.positive,h.nonneg,h.low,h.left.reduce hm hq,h.right.reduce hm hq,?_,?_⟩
  · intro S hs
    exact (sum_le_sum (fun _ hx => h.left.weight_mono hm hq (mem_filter.mp hx).1)).trans (h.hits S hs)
  intro S hs
  exact (sum_le_sum (fun _ hx => h.right.weight_mono hm hq (mem_filter.mp hx).1)).trans (h.hits' S hs)

def sparseRate (ρ t : ℝ) := (1-ρ)*t⁻¹
def accuracy (ρ t w : ℝ) := Real.exp (-(ρ^4/4096)*(t*w^2))
def sharpen (u : Test) (π : ℝ) : Test := {u with π := π}

theorem Valid.sharpen (h : Valid u L R) {π : ℝ} (hp : 0 < π) :
    Valid (Robust.sharpen u π) L R :=
  ⟨h.caps,h.J,h.ρ,h.small,h.θ,h.χ,h.β,h.τ,hp,h.right,h.left,h.records,h.sample⟩

theorem Local.sharpen (h : Local P Q q m a b u) (π : ℝ) :
    Local P Q q m a b (Robust.sharpen u π) :=
  ⟨h.positive,h.nonneg,h.low,h.left,h.right,h.hits,h.hits'⟩

namespace Regime
variable (h : Regime ρ t w x y D)
include h

theorem sparse_pos : 0 ≤ sparseRate ρ t := mul_nonneg (sub_nonneg.mpr h.one) (inv_pos.mpr h.tp).le
theorem sparse_le : sparseRate ρ t ≤ t⁻¹ :=
  mul_le_of_le_one_left (inv_pos.mpr h.tp).le (by linarith only [h.pos])

theorem more_accurate : accuracy ρ t w ≤ cut ρ t w := by
  rw [accuracy,cut,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right h.large (mul_pos (mul_pos h.pos h.tp) h.slots).le,
    mul_pos (mul_pos h.pos h.tp) h.slots]

theorem exact_paid :
    probesNeeded ρ t w x y * (ρ^4/4096*(t*w^2)) ≤ ρ*(t*x*y)*Real.log t := by
  have h₁ := h.upper
  have ht := h.tp
  have hx := h.xp
  have hy := h.yp
  have hp := h.pos
  have hl := Real.log_nonneg h.many
  unfold price at h₁
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at h₁
  linarith only [mul_le_mul_of_nonneg_left h₁ (mul_pos hp ht).le,
    show 0 ≤ ρ*t*x*y*Real.log t by positivity]
end Regime

end
end Robust
