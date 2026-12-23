import KeepCoefficient

/-!
# The punctured limit and the strict positivity test
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

open Filter Topology

theorem asymptotic (hb : Based H W) (z h w : V → ℝ) :
    Tendsto (fun t : ℝ => gap H W z (fun v => t * h v) w / t^3)
      (𝓝[≠] 0) (𝓝 (cubic H W z h w)) := by
  have ht := (continuous_scaled H W z h w).tendsto 0
  rw [scaled_zero] at ht
  apply (ht.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t ≠ 0 := ht
  rw [factor_gap hb,mul_div_cancel_left₀ _ (pow_ne_zero 3 hn)]

theorem cubic_zero (hb : Based H W) (hz : ∀ v, 0 < z v) (hh : ∀ v, 0 < h v)
    (hw : ∀ v, 0 < w v) : cubic H W z h w = 0 ↔ matroidal H W := by
  rw [matroid_iff hb]
  constructor
  · intro he
    by_contra hn
    obtain ⟨Z,hs,hc,R,hr,ht⟩ := witness hn
    apply he.not_gt
    have hn (Z : Finset V) := mul_nonneg (Rounding.product_nn (fun v => (hz v).le) Z)
      (mul_nonneg (charge_nn (core H Z) (fun v => (hh v).le) (fun v => (hw v).le))
      (sum_nonneg (s:=pairs H Z) fun R _ => Rounding.product_nn (fun v => (hh v).le) R))
    exact lt_of_lt_of_le (mul_pos (prod_pos (fun v _ => hz v)) (mul_pos
      (sum_pos (fun v _ => mul_pos (hw v) (hh v)) hc)
      (sum_pos (fun R _ => prod_pos fun v _ => hh v)
        (show (pairs H Z).Nonempty from ⟨R,mem_filter.mpr ⟨hr,ht⟩⟩))))
      (single_le_sum (s:=W.powerset) (fun X _ => hn X) (mem_powerset.mpr hs))
  intro hreg
  refine sum_eq_zero fun Z hs => ?_
  by_cases hc : (core H Z).Nonempty
  · have hr : ¬(repairs H Z).Nonempty := fun hn =>
      hreg Z (mem_powerset.mp hs) (bad_iff.mpr ⟨hc,hn⟩)
    simp [pairs,not_nonempty_iff_eq_empty.mp hr]
  simp [charge,not_nonempty_iff_eq_empty.mp hc]

end
end Flagship.Containers.Routing.Persistence
