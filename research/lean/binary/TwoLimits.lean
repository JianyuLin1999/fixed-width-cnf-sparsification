import TwoOptima

/-!
# Four limits as the number of cover bits per variable tends to zero
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


def Leading (P : ℝ → ℝ → Prop) (C : ℝ) :=
  Tendsto (fun ε => optimum P ε / scale ε) (𝓝[>] 0) (𝓝 C)

theorem leading {P : ℝ → ℝ → Prop} (hc : 0 < C)
    (hh : ∀ α : ℝ, 0 < α → ∀ᶠ ε : ℝ in 𝓝[>] 0, Squeezed P ε α C) :
    Leading P C := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    let α := (C-a)/(2*C)
    have hα : 0 < α := div_pos (sub_pos.mpr ha) (by positivity)
    have hlo : a < (1-α)*C := by unfold α; field_simp; linarith
    filter_upwards [hh α hα,scale_top.eventually_gt_atTop 0] with ε he hε
    exact (lt_div_iff₀ hε).mpr ((mul_lt_mul_of_pos_right hlo hε).trans_le he.1)
  intro a ha
  let α := (a-C)/(2*C)
  have hα : 0 < α := div_pos (sub_pos.mpr ha) (by positivity)
  have hhi : (1+α)*C < a := by unfold α; field_simp; linarith
  filter_upwards [hh α hα,scale_top.eventually_gt_atTop 0] with ε he hε
  exact (div_lt_iff₀ hε).mpr (he.2.trans_lt (mul_lt_mul_of_pos_right hhi hε))

/-- The same partition witnesses all four upper bounds, although the infima
are taken separately, allowing even overlapping signed covers. -/
theorem exact_constants :
    Leading (Feasible 2) (1/8) ∧ Leading SlotsAt (1/4) ∧
    Leading PeakAt 1 ∧ Leading VariableAt 1 := by
  refine ⟨leading (by norm_num) ?_,leading (by norm_num) ?_,
    leading zero_lt_one ?_,leading zero_lt_one ?_⟩
  · exact fun _ h => (brackets h).mono fun _ he => he.1
  · exact fun _ h => (brackets h).mono fun _ he => he.2.1
  · exact fun _ h => (brackets h).mono fun _ he => he.2.2.1
  exact fun _ h => (brackets h).mono fun _ he => he.2.2.2

end
end Flagship.Binary
