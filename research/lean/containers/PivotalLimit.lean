import PivotalGeneral

/-!
# A near-unit leading coefficient for the upper estimate
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Pivotal
open Shadow
variable {X Z D : Finset V} {c w : ℝ} {f : Finset V → ℝ}

/-- An eventual upper bound only. No claim of optimality for the comparison itself. -/
theorem leading (hr : ranked H W r) (hp : 0 < p) (hp' : p ≤ 1) (he : 0 < e)
    (hl : ((2+e)^2/e^2) ≤ Real.log r) :
    ∃ G, Covers G H ∧ coin W p (okay H) ≤
      Real.exp (-bill (p*Real.log r/((1+e)*r)) G) := by
  have hl₀ := lt_of_lt_of_le (by positivity) hl
  have hr₀ : 1 < (r:ℝ) := (Real.log_pos_iff (by positivity)).mp hl₀
  have hr' : 0 < r := by exact_mod_cast (show (0:ℝ) < r by linarith)
  let x := 2 * Real.log r / (2+e)
  have hx : 0 < x := by unfold x; positivity
  have ht : (2+e)/e ≤ Real.log r-x := by
    unfold x
    field_simp
    field_simp at hl
    nlinarith
  have ha : (2+e)/e ≤ Real.exp (Real.log r - x) := by
    linarith [Real.add_one_le_exp (Real.log r-x)]
  rw [Real.exp_sub,Real.exp_log (by linarith)] at ha
  have hb := (div_le_div_iff₀ he (Real.exp_pos x)).mp ha
  refine bounded_price hr hr' hp hp' hx (by positivity) ?_
  unfold x at *
  field_simp
  linarith

end Pivotal

end
end Flagship.Containers.Routing
