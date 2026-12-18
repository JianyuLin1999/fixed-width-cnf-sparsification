import OverlapSandwich

/-!
# Limit along every sequence of feasible budgets
-/
namespace Flagship.Binary.Multiplicity
open Finset Function Rate
open scoped Classical
noncomputable section
variable {b t s n h m i j k : ℕ} {L p q x y ρ : ℝ}
variable {F G : CNF (t*b)} {c : Clause (t*b)}
variable {u v : Fin t} {a d e : Fin b}
variable {z : Word t b} {w : Pattern t b} {A : Assignment (t*b)}
variable {P : Finset (Fin (t*b))} {J : Finset (Fin t)}
variable {C : Fin m → CNF (t*b)}
open Filter Topology

def errorTerm (b t : ℕ) := Real.log (4*((b:ℝ)+2))/t+2*(Real.log (t:ℝ)/t)

theorem error_zero (b : ℕ) : Tendsto (errorTerm b) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₁ := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hn
  have h₂ := tendsto_inv_atTop_zero.comp hn
  unfold errorTerm
  simpa [Function.comp_def,div_eq_mul_inv] using
    (h₂.const_mul (Real.log (4*((b:ℝ)+2)))).add (h₁.const_mul 2)

theorem precision (hb : 2 < b) (ht : 0 < t) (hs : s ≤ t) :
    rate b (s/(t:ℝ)) ≤ Real.log (optimum t b s) / t ∧
      Real.log (optimum t b s) / t ≤ rate b (s/(t:ℝ)) + errorTerm b t := by
  obtain ⟨hl,hu⟩ := sandwich hb ht hs
  have hp := base_pos hb ht hs
  have ht' : (0:ℝ) < t := by positivity
  rw [← log_base hb ht hs]
  refine ⟨div_le_div_of_nonneg_right (Real.log_le_log hp hl) ht'.le,?_⟩
  refine (div_le_div_of_nonneg_right (Real.log_le_log (hp.trans_le hl) hu) ht'.le).trans ?_
  rw [Real.log_mul (by positivity) hp.ne',
    Real.log_mul (by positivity) (by positivity),Real.log_pow]
  unfold errorTerm
  push_cast
  exact le_of_eq (by ring)

theorem limit (hb : 2 < b) (S : ℕ → ℕ) (hs : ∀ t, S t ≤ t)
    (h : Tendsto (fun t => (S t:ℝ) / t) atTop (𝓝 x)) :
    Tendsto (fun t => Real.log (optimum t b (S t)) / t) atTop (𝓝 (rate b x)) := by
  have h₁ : Tendsto (fun t => rate b ((S t:ℝ) / t)) atTop (𝓝 (rate b x)) :=
    (rate_continuous hb).continuousAt.tendsto.comp h
  have h₂ := h₁.add (error_zero b)
  rw [add_zero] at h₂
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
  · filter_upwards [eventually_gt_atTop 0] with t ht using (precision hb ht (hs t)).1
  · filter_upwards [eventually_gt_atTop 0] with t ht using (precision hb ht (hs t)).2

end
end Flagship.Binary.Multiplicity
