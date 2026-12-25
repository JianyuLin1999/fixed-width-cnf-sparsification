import EdgeEarly
import EdgeLate

/-!
# One mixing weight for the entire graph
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {a b c d h k m p q r s t u x y z θ δ T : ℝ}

variable {η : ℝ}

theorem strain_nn (hd : u ≤ d) : 0 ≤ strain u d := add_nonneg (abs_nonneg _) (sub_nonneg.mpr hd)

/-- A uniform positive remainder on every compact time interval inside (0,∞). -/
theorem scalar_slack (ht : 0 < t) (hn : 0 ≤ η) (hh : η ≤ 1/4)
    (ha : η ≤ t^2/100000) (hb : η ≤ 1/(16000*t^2)) :
    ∃ θ ∈ Set.Icc (0:ℝ) 1, ∀ u d : ℝ, 0 ≤ u → u ≤ d → rebate t*d ≤ log (t/rebate t) →
      ∃ p ∈ Set.Icc (0:ℝ) 1, demand t θ u d + η*strain u d ≤ saving u d p := by
  suffices h : ∃ θ ∈ Set.Icc (0:ℝ) (1/2), ∀ u d : ℝ, 0 ≤ u → u ≤ 1 → 1 < d →
      rebate t*d ≤ log (t/rebate t) →
      ∃ p ∈ Set.Icc (0:ℝ) 1, demand t θ u d + η*strain u d ≤ saving u d p by
    obtain ⟨θ,hθ,h⟩ := h
    have hq : θ ∈ Set.Icc (0:ℝ) 1 := ⟨hθ.1,by linarith [hθ.2]⟩
    refine ⟨θ,hq,?_⟩
    intro u d hu hd hv
    rcases le_or_gt d 1 with h₁|h₁
    · exact ⟨1,⟨zero_le_one,le_rfl⟩,
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hh (strain_nn hd))).trans
          (demand_low ht hθ hu hd h₁)⟩
    rcases le_total u 1 with h₂|h₂
    · exact h u d hu h₂ h₁ hv
    obtain ⟨p,_,hp⟩ := h 1 d zero_le_one le_rfl h₁ hv
    have hm := demand_anti ht hq zero_le_one (zero_le_one.trans h₁.le) h₂ le_rfl
    have he : strain u d ≤ strain 1 d := by unfold strain; linarith
    refine ⟨0,⟨le_rfl,zero_le_one⟩,(add_le_add hm (mul_le_mul_of_nonneg_left he hn)).trans
      (hp.trans ?_)⟩
    unfold saving
    linarith only [mul_nonneg (sq_nonneg p) (sub_nonneg.mpr h₁.le)]
  rcases le_total t 2 with h|h
  · refine ⟨(1-t/12)/2,⟨by linarith,by linarith⟩,?_⟩
    intro u d hu hu' hd hv
    obtain ⟨p,hp,he⟩ := early ht h hu hu' hd hv
    exact ⟨p,hp,(add_le_add le_rfl
      (mul_le_mul_of_nonneg_right ha (strain_nn (hu'.trans hd.le)))).trans he⟩
  refine ⟨discount t,discount_bounds ht,?_⟩
  intro u d hu hu' hd hv
  obtain ⟨p,hp,he⟩ := late h hu hu' hd hv
  exact ⟨p,hp,(add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hb (strain_nn (hu'.trans hd.le)))).trans he⟩

/-- A single convex combination works for every vertex and every legal sample.
The removal probability may adapt to the residual and total neighbourhood weights. -/
theorem scalar (ht : 0 < t) :
    ∃ θ ∈ Set.Icc (0:ℝ) 1, ∀ u d : ℝ, 0 ≤ u → u ≤ d → rebate t*d ≤ log (t/rebate t) →
      ∃ p ∈ Set.Icc (0:ℝ) 1, demand t θ u d ≤ saving u d p := by
  simpa only [zero_mul,add_zero] using
    scalar_slack ht le_rfl (by norm_num) (by positivity) (by positivity)

end
end Flagship.Containers.Routing.Precision.Dyad.Exact
