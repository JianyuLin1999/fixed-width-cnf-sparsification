import DelayOptimal
import EdgeWeighted

/-!
# An exact graph value and the universal logarithmic order
-/
namespace Flagship.Containers.Routing.Delay
open Finset Function Fragments Real
open Profile Pivotal Precision Precision.Spectrum
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {w : V → ℝ} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z M T L u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

theorem graph (ht : 0 < t) : delay 2 t = log (2-exp (-t)) := by
  apply le_antisymm
  · rw [best (by decide) ht _ false]
    intro T hT
    exact dominate (by decide) hT ht false fun _ _ _ hq hr hc =>
      Dyad.Exact.weighted hr (fun _ => hq) ht.le hc
  apply exp_le_exp.mp
  have he := (mul_le_mul_of_nonneg_left (edge (by decide : 1 ≤ 2) ht false)
    (exp_pos _).le).trans (unit_lower (by decide) ht)
  rw [geom] at he
  rw [exp_log (by linarith [exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)] : 0 < 2-exp (-t))]
  norm_num [sum_range_succ] at he
  linarith only [he]

theorem edge_loss (hr : 1 ≤ r) (ht : 0 < t) :
    log (∑ i ∈ range r, (1-exp (-t))^i) ≤ delay r t := by
  have he := (mul_le_mul_of_nonneg_left (edge hr ht false)
    (exp_pos _).le).trans (unit_lower hr ht)
  rw [geom] at he
  have hh : 0 < 1-exp (-t) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  exact (log_le_iff_le_exp (sum_pos (fun _ _ => by positivity)
    ⟨0,mem_range.mpr hr⟩)).mpr he

theorem log_order (hr : 2 ≤ r) (ht : 0 < t) :
    min t (log r)/2 ≤ delay r t ∧ delay r t ≤ 2^(66:ℕ)*min t (log r) := by
  obtain ⟨h₁,h₂⟩ := order hr ht
  refine ⟨h₁,h₂.trans ?_⟩
  rcases le_total t (log r) with hh|hh
  · rw [min_eq_left hh]
    exact (min_le_left _ _).trans (le_mul_of_one_le_left ht.le (by norm_num))
  rw [min_eq_right hh]
  apply (min_le_right _ _).trans
  unfold allowance
  linarith only [Erasure.scale_le_log hr]

end
end Flagship.Containers.Routing.Delay
