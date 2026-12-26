import HeavyExact

/-!
# The critical limit in the class with one light vertex per edge
-/
namespace Flagship.Containers.Routing.Precision.Heavy
open Finset Fragments Profile Pivotal Real Filter Topology
open scoped Classical
noncomputable section
variable {n m : ℕ} {a b h k p t u x y z L C : ℝ}

theorem critical_miss (a : ℝ) :
    Tendsto (fun r : ℕ => miss (log r+a) r) atTop (𝓝 (1-exp (-exp (-a)))) := by
  have he := (tendsto_const_nhds (x:=(1:ℝ))).sub
    (Real.tendsto_one_add_div_pow_exp (-exp (-a)))
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have h : 0 < (r:ℝ) := by exact_mod_cast hr
  simp only [miss,show -(Real.log r+a) = -a - Real.log r by ring,exp_sub,exp_log h]
  simp only [neg_div,sub_eq_add_neg]

theorem critical (a : ℝ) (m : ℕ) :
    Tendsto (fun r : ℕ => sSup (attainable r (log r+a) m)) atTop
      (𝓝 ((1-exp (-exp (-a)))^m)) := by
  have ht : Tendsto (fun r : ℕ => log r) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ((critical_miss a).pow m).congr' ?_
  filter_upwards [eventually_ge_atTop 1,ht.eventually (eventually_ge_atTop (-a))]
    with r hr hu
  exact (integer_exact hr (show 0 ≤ log r+a by linarith) m).csSup_eq.symm

end
end Flagship.Containers.Routing.Precision.Heavy
