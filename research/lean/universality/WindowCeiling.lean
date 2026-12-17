import WindowBarrier

/-!
# An unconditional upper bound on the full critical window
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


theorem window_zero (hΔ : 2 ≤ Δ) (x : ℝ) :
    Tendsto (fun n => window n Δ x) atTop (𝓝 0) := by
  have ha : 0 < exponent (Δ+1)/2 := by unfold exponent; positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (rate_vanish ha)
    ((window_bounds hΔ x).mono fun _ h => h.1) ?_
  filter_upwards [window_bounds hΔ x,root_upper hΔ ha (show (0:ℝ) ≤ 2 by norm_num)] with n h hh
  refine h.2.1.trans (hh.trans ?_)
  unfold rate
  rw [show -exponent (Δ+1)+exponent (Δ+1)/2 = -(exponent (Δ+1)/2) by ring]

def cutoff (n k Δ : ℕ) := k+extra (n-k) Δ

def windowLaw (n k Δ : ℕ) (x : ℝ) := poissonLE (Real.exp (-x)) (cutoff n k Δ)

def universalChance (n k Δ : ℕ) (x : ℝ) :=
  coin (pairs n) (window n Δ x) fun G => mark (UniversalOn G (n-k) Δ)

def coverChance (n k Δ : ℕ) (x : ℝ) :=
  coin (pairs n) (window n Δ x) fun G => mark (isolatedCount Δ G ≤ cutoff n k Δ)

theorem cutoff_poisson (hΔ : 2 ≤ Δ) (x : ℝ) (k : ℕ) :
    Tendsto (fun n => coverChance n k Δ x - windowLaw n k Δ x) atTop (𝓝 0) := by
  have h (s : ℕ) := ((window_poisson hΔ x s).sub_const (poissonLE (Real.exp (-x)) s))
  simp only [sub_self] at h
  have hb := ((h k).abs.add (h (k+1)).abs)
  simp only [abs_zero,add_zero] at hb
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (.of_forall fun _ => abs_nonneg _) (.of_forall fun n => ?_)
  rw [Function.comp_apply]
  unfold coverChance windowLaw cutoff extra
  split
  · rw [Nat.add_zero]
    exact le_add_of_nonneg_right (abs_nonneg _)
  exact le_add_of_nonneg_left (abs_nonneg _)

theorem window_ceiling (hΔ : 2 ≤ Δ) (x : ℝ) (k : ℕ) :
    Tendsto (fun n => max (universalChance n k Δ x - windowLaw n k Δ x) 0)
      atTop (𝓝 0) := by
  have hh := ((cutoff_poisson hΔ x k).add
    ((window_zero hΔ x).mul (window_moments hΔ x 2))).max (tendsto_const_nhds (x:=(0:ℝ)))
  simp only [zero_mul,add_zero,max_self] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (.of_forall fun _ => le_max_right ..) ?_
  filter_upwards [window_bounds hΔ x,eventually_ge_atTop k] with n hn hk
  have hu := universality_ceiling hn.1 hn.2.2.1 n (n-k) Δ
  rw [Nat.sub_sub_self hk] at hu
  refine max_le_max ?_ le_rfl
  rw [sub_add_eq_add_sub]
  exact sub_le_sub_right hu _


end
end Flagship.Containers.Routing.Universality.Pivot
