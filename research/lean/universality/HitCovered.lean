import HitPremise

/-!
# Universality on the event of full coverage at a fixed window point
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

namespace Hit

theorem joint_limit (hΔ : 2 ≤ Δ) (hi : FactorInput Δ) (x : ℝ) :
    Tendsto (fun n => jointFail n Δ (window n Δ x)) atTop (𝓝 (missingLaw x)) := by
  have hd := Nat.succ_pos Δ
  obtain ⟨ha,ha'⟩ := breakPoint_range (show 3 ≤ Δ+1 by omega)
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro y hy
    filter_upwards [(missing_limit hΔ x).eventually_const_le
      (show (y+missingLaw x)/2 < missingLaw x by linarith),window_bounds hΔ x] with n h hp
    exact lt_of_lt_of_le (show y < missing n Δ (window n Δ x) by linarith)
      (coin_mono hp.1 hp.2.2.1 fun G _ => mark_order Or.inr)
  intro y hy
  let e := (y-missingLaw x)/128
  have he : 0 < e := div_pos (sub_pos.mpr hy) (by norm_num)
  obtain ⟨z,hz,hz'⟩ := close_below x he
  obtain ⟨w,hw,hw'⟩ := close_below z he
  filter_upwards [both_fixed hΔ hz,deletion_trial hΔ hi ha ha' hw he,
      (fraction ha ha' hd).eventually_le_const he,slack_vanish.eventually_le_const he,
      (missing_limit hΔ z).eventually_const_le
        (show missingLaw z-e < missingLaw z by linarith)] with n h hf hl hs hm
  rw [abs_lt] at hz' hw'
  unfold e at *
  linarith

def failureDespiteCoverage (n Δ : ℕ) (p : ℝ) :=
  coin (pairs n) p fun G => mark (isolatedCount Δ G = 0 ∧ ¬AllDegree G Δ)

theorem covered_failure_eq (n Δ : ℕ) (p : ℝ) :
    failureDespiteCoverage n Δ p = jointFail n Δ p - missing n Δ p := by
  apply eq_sub_of_add_eq
  have he : (fun G : Host n => mark (isolatedCount Δ G = 0 ∧ ¬AllDegree G Δ) +
      mark (¬isolatedCount Δ G ≤ 0)) = joint Δ := by
    funext G
    by_cases h : isolatedCount Δ G = 0 <;> simp [h,mark,joint]
  rw [failureDespiteCoverage,missing,jointFail,←coin_plus,he]

/-- Even on orders with a residue, failure of universality at full coverage has
vanishing probability in the critical window. -/
theorem covered_failure (hΔ : 2 ≤ Δ) (hi : FactorInput Δ) (x : ℝ) :
    Tendsto (fun n => failureDespiteCoverage n Δ (window n Δ x)) atTop (𝓝 0) := by
  simpa only [covered_failure_eq,sub_self] using (joint_limit hΔ hi x).sub (missing_limit hΔ x)

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
