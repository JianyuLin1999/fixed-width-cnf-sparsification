import DegreeFanTime

/-!
# Logarithmic multipliers are necessary even for connected uniform systems with few edges
-/
namespace Flagship.Containers.Routing.Degree
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {W T : Finset V}
variable {m k : ℕ} {z : Fin m} {p a : ℝ}

theorem fan_log (hm : 3 ≤ m) {l : ℕ} (hl : 0 < l) :
    ∃ (n : ℕ) (H : Graph (Fin n × Fin m)) (p : ℝ), SparseExample H m (m+1) ∧
      l * m * H.card ≤ (l+1) * Fintype.card (Fin n × Fin m) ∧
      0 < p ∧ p ≤ 1/2 ∧ Real.log (m+1)/(1+fanTime m) ≤ m*p ∧ m*p ≤ Real.log (m+1) ∧
      1/8 < coin univ p (okay H) := by
  have h : 2 ≤ m := by omega
  obtain ⟨n,H,hs,he,hp⟩ := fan_example h (show m < m+1 by omega) hl
  obtain ⟨ha,hu,h₁⟩ := fan_time h
  have ht : chance (fanTime m) ≤ 1/2 := by
    refine (chance_increasing hu).trans ?_
    rw [chance,Real.exp_neg,Real.exp_log (by norm_num)]
    norm_num
  have hx : 0 < chance (fanTime m) := by
    rw [chance]
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  refine ⟨n,H,_,hs,he,hx,ht,(fan_ratio h).1,(fan_ratio h).2,?_⟩
  have h₂ : chance (fanTime m) ^ (m+1-m) ≤ (1/2:ℝ) := by
    simpa using ht
  have h₃ : Real.exp (-1) < 3/8 := by
    rw [Real.exp_neg,←one_div,div_lt_iff₀ (Real.exp_pos _)]
    linarith [Real.exp_one_gt_d9]
  exact lt_of_lt_of_le (by linarith) (hp _ hx.le (chance_top _))

end
end Flagship.Containers.Routing.Degree
