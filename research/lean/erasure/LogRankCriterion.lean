import LogRankUniform

/-!
# A single price detects the sharp uniform regime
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

open Filter Topology Precision Precision.Spectrum
variable {R : ℕ → ℕ} {T : ℕ → ℝ}

def UnitRate (R : ℕ → ℕ) (T : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    worst (R i) 1 (T i) false ≤ exp (-((1-ε)*T i))

theorem UniformRate.unit (hu : UniformRate R T) : UnitRate R T := by
  intro ε he
  filter_upwards [hu ε he] with i hi
  simpa only [mul_one] using (hi 1 one_pos false).2

theorem UnitRate.logarithmic (hu : UnitRate R T) (hr : ∀ i, 1 ≤ R i)
    (ht : Tendsto T atTop atTop) :
    Tendsto (fun i => log (R i)/T i) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let d := min (ε/3) (1/3)
  have hd : 0 < d := lt_min (by linarith) (by norm_num)
  have hv : d ≤ ε/3 := min_le_left _ _
  have hw : d ≤ 1/3 := min_le_right _ _
  filter_upwards [hu d hd,ht.eventually_gt_atTop 0,
    (ht.const_div_atTop (log 2)).eventually_lt_const hd] with i hi hp hc
  have hh := (div_lt_iff₀ hp).mp hc
  have hn := necessary (hr i) hp false
    (show log 2 ≤ (1-d)*T i by nlinarith) hi
  have h₀ := log_nonneg (show (1:ℝ) ≤ R i from by exact_mod_cast hr i)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg h₀ hp.le),div_lt_iff₀ hp]
  nlinarith

theorem sharp_regime (hr : ∀ i, 1 ≤ R i) (ht : Tendsto T atTop atTop) :
    (Tendsto (fun i => log (R i)/T i) atTop (𝓝 0) ↔ UniformRate R T) ∧
    (UniformRate R T ↔ UnitRate R T) :=
  ⟨⟨suffices_log hr ht,fun hu => hu.unit.logarithmic hr ht⟩,
    ⟨UniformRate.unit,fun hu => suffices_log hr ht (hu.logarithmic hr ht)⟩⟩

end
end Flagship.Containers.Routing.Erasure
