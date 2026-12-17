import PeakAbsent

/-!
# Splitting off the main exponential without a loss in its coefficient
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

theorem outside_budget (hw : ∀ v, 0 < w v) (hc : Costly H w T) (S : Finset V) :
    Costly (outside H S) w (T-∑ v ∈ S, w v) := by
  intro A hA
  rw [sub_le_iff_le_add',←sites_price]
  exact (hc _ (recover hA)).trans (union_bill hw _ _)

theorem Late.extra (h : Late r t ζ) (hs : ζ/16 ≤ s) :
    t+t*ζ^9 ≤ t*s+(1-3/2*ζ^2)*t := by
  have hh := pow_le_pow_of_le_one h.pos.le h.unit (show 2 ≤ 9 by decide)
  have ha : 1+ζ^9 ≤ s+(1-3/2*ζ^2) := by
    linarith [mul_le_mul_of_nonneg_left h.small h.pos.le, h.pos]
  linarith [mul_le_mul_of_nonneg_left ha h.tp.le]

theorem avoid (h : Late r t ζ) (hr : ranked H W r) (hw : ∀ v, 0 < w v)
    (hc : Costly H w T) (hs : S ⊆ W) (hH : H ⊆ K)
    (hm : ζ/16 ≤ ∑ v ∈ S, w v) :
    survive K W w t ≤ Real.exp (-(t*T)) + ζ^3 * Real.exp (-t) + mean W w t (uses_site K S) := by
  refine (unmarked hw h.tp.le hs hH).trans (add_le_add ?_ le_rfl)
  refine (mul_le_mul_of_nonneg_left (pulsed h (outside_rank hr S) hw (outside_budget hw hc S))
    (Real.exp_pos _).le).trans ?_
  rw [mul_add,←Real.exp_add,←Real.exp_add]
  refine add_le_add (Real.exp_le_exp.mpr (by linarith)) ?_
  rw [←neg_add]
  exact h.decay (h.extra hm)

end
end Flagship.Containers.Routing.Precision
