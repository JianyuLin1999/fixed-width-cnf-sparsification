import PivotLimits

/-!
# Uniform amplification for all linear remainders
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


theorem linear_rates (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, a*n < (m:ℝ) →
      Universality.scale n * rate m (x+y) ≤ rate n x := by
  have ht := (scale_vanish hy).mul_const (a^(-(x+y)))
  rw [zero_mul] at ht
  filter_upwards [ht.eventually_le_const (by norm_num : (0:ℝ) < 1),
    eventually_gt_atTop (0:ℕ)] with n hh hn
  intro m hm
  have h : rate m (x+y) ≤ a^(-(x+y)) * rate n (x+y) := by
    unfold rate
    rw [←Real.mul_rpow ha.le (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hm.le (by linarith)
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans ?_
  rw [rate_add hn,show (Universality.scale n:ℝ) * (a^(-(x+y)) * (rate n x * rate n y)) =
    Universality.scale n * rate n y * a^(-(x+y)) * rate n x by ring]
  exact mul_le_of_le_one_left (rate_pos hn _).le hh

theorem ready_linear (hΔ : 2 ≤ Δ) (hr : 1 ≤ ρ)
    (hprep : Preparatory Δ) (ha : 0 < a) (hx : 0 < α) (he : 0 < η)
    (hk : 1/ρ = α+4*η) :
    ∀ᶠ n : ℕ in atTop, LinearReady n Δ ρ a (rate n (α+η)) := by
  let p := fun m => rate m (α+3*η)
  have ht := spanning hΔ hr he hprep p (by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    exact ⟨le_of_eq (by unfold p rate;rw [show -1/ρ+η = -(α+3*η) by rw [neg_div,hk];ring]),
      rate_le_one hm (by positivity)⟩)
  obtain ⟨N,hN⟩ := (ht.eventually_le_const (by norm_num : (0:ℝ) < 1/2)).exists_forall_of_atTop
  filter_upwards [(poly_grows ha).eventually_ge_atTop (N:ℝ),
    linear_rates ha (by positivity : 0 < α+η) (by positivity : 0 < 2*η)] with n hn hu
  intro m hm _
  have hm' : N < m := by exact_mod_cast hn.trans_lt hm
  refine ⟨p m,(rate_pos (by omega) _).le,rate_le_one (by omega) (by positivity),hN _ hm'.le,?_⟩
  simpa [p,show α+η+2*η = α+3*η by ring] using hu m hm

end
end Flagship.Containers.Routing.Universality.Pivot
