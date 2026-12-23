import WalkGrowth

/-!
# A single normalization for the central bounds
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real Filter Topology
variable {M R : ℕ → ℕ}

namespace Gates

def budget (m : ℕ) (d : ℝ) := log m * (cap (log m) d + remainder m)

theorem budget_limit (hm : Tendsto M atTop atTop) {D F : ℕ → ℝ}
    (hf : Tendsto F atTop (𝓝 a))
    (hd : Tendsto (fun n => D n * F n) atTop (𝓝 c)) :
    Tendsto (fun n => budget (M n) (D n) * F n) atTop (𝓝 c) := by
  have ht := tendsto_log_atTop.comp (mlimit hm)
  have h₁ := ((hd.add ((ht.const_div_atTop 2).mul hf)).div (bases hm) (by norm_num))
  have h := (h₁.add ((ht.const_div_atTop 1).mul hf)).add ((negligible hm).mul hf)
  simp only [zero_mul,add_zero,div_one,Function.comp_apply] at h
  refine h.congr' ?_
  filter_upwards [size_conditions hm] with n hn
  have hp : 0 < log (M n) := by linarith only [hn.1]
  have hb : 0 < base (log (M n)) := by linarith only [hn.2.1,hp]
  simp only [Pi.div_apply,budget,cap,ratio]
  field_simp

theorem holds (hm : Tendsto M atTop atTop) (hr : Tendsto R atTop atTop) :
    ∀ᶠ n in atTop, gap (M n) (R n) ≤ log (M n)^2 →
      log (M n) * threshold (M n) (R n) ≤ budget (M n) (expense (M n) (R n)) ∧
      log (M n) * threshold (M n) (R n) ≤ budget (M n) (penalty (M n) (R n)) := by
  filter_upwards [size_conditions hm,hm.eventually_gt_atTop 0,hr.eventually_gt_atTop 0]
    with n hh hn hk hg
  obtain ⟨hl,ht,hs⟩ := hh
  have hp : 0 ≤ log (M n) := by linarith
  exact ⟨mul_le_mul_of_nonneg_left
    (window hn hk hl ht hs hg le_rfl (estimate hl hk)) hp,
    mul_le_mul_of_nonneg_left (upper hn hk hl ht hs hg) hp⟩

end Gates

end
end Flagship.Containers.Routing.Half.Walk
