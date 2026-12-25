import SpectrumBand
import SpectrumZero

/-!
# The leading integer and exponential convergence at each fixed price
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

open Filter Topology

theorem exponential (hr : 1 ≤ r) (hT : 0 ≤ T) :
    ∃ C η L : ℝ, 0 < C ∧ 0 < η ∧ 0 < L ∧ ∀ t ≥ L, ∀ strict : Bool,
      |exp (t*T) * worst r T t strict - index r T| ≤ C * exp (-(t*η)) := by
  rcases hT.eq_or_lt with hT|hT
  · subst T
    refine ⟨1,1,1,one_pos,one_pos,one_pos,?_⟩
    intro t ht strict
    simp [zero_worst hr (zero_lt_one.trans_le ht) strict,zero_index hr,(exp_pos _).le]
  obtain ⟨δ,hd,hd',hn⟩ := gap r _ T (maximal r hT.le)
  let h := max r 12
  have hh : 12 ≤ h := le_max_right _ _
  have hr' : r ≤ 2^h := (le_max_left _ _).trans Nat.lt_two_pow_self.le
  let L := max 1 (horizon r T δ)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨coefficient h (index r T),δ/4,L,by unfold coefficient; positivity,
    by positivity,hL,?_⟩
  intro t ht strict
  exact band hr hT hh hr' hd hd' (realize hr hT.le) hn (hL.trans_le ht)
    ((le_max_right _ _).trans ht) strict

theorem decay (hη : 0 < η) (c : ℝ) :
    Tendsto (fun t : ℝ => c * exp (-(t*η))) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t * η) atTop atTop :=
    tendsto_id.atTop_mul_const hη
  simpa only [mul_zero,Function.comp_def] using
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul c

theorem limit (hr : 1 ≤ r) (hT : 0 ≤ T) (strict : Bool) :
    Tendsto (fun t => exp (t*T) * worst r T t strict) atTop (𝓝 (index r T : ℝ)) := by
  obtain ⟨C,η,L,_,hη,_,hb⟩ := exponential hr hT
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (decay hη C)
      (.of_forall fun _ => norm_nonneg _) ?_)
  filter_upwards [eventually_ge_atTop L] with t ht
  simpa only [Real.norm_eq_abs] using hb t ht strict

end
end Flagship.Containers.Routing.Precision.Spectrum
