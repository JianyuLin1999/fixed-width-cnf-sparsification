import TunedSlot
import PolyQueries

/-!
# Translation estimates on the new field scale
-/
namespace Flagship.Tuned
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {d k n m : ℕ}


open Flagship.Poly Roots Grid Challenge Spectrum
variable {K B : Type*} [Field K] [Fintype K] [Fintype B] [Nonempty B]

set_option maxHeartbeats 400000 in
theorem moved_variance (E : Fin (n+1) × B ↪ K) (R : Finset (Vec K (n+1)))
    (half : Fintype.card (Vec K (n+1)) = 2 * R.card)
    (hc : Fintype.card B = 2^d) (T : Finset (Point (n+1) B K) → Prop) :
    let ρ := deletedDensity (draw E) (n+1) T
    ∑ v : R, (hitRate (fun a : R => read E a.val) T v - ρ)^2 ≤
      (2 * ((n+1:ℕ):ℝ) * ρ / (2:ℝ)^d) * Fintype.card R := by
  intro ρ
  have bound := restricted_variance (shift E) _ (by positivity : 0 ≤ (n:ℝ) / Fintype.card B)
    (line_count E) (fun o v => ind (T (read E v o)))
    (fun o v => by unfold ind; split <;> norm_num)
    (fun o u v => by rw [unchanged_read]) ρ (total E T) R half
  have hr : 0 ≤ ρ := div_nonneg (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => nonneg _) (by positivity)
  have hR : Fintype.card R = R.card := Fintype.card_coe _
  rw [hR]
  rw [← sum_attach] at bound
  apply bound.trans
  rw [hc, Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ = (2 * (n:ℝ) * ρ / (2:ℝ)^d) * R.card := by ring
    _ ≤ _ := by gcongr; omega

/-- The complete local geometry required by the Boolean slot theorem. -/
theorem sampler (E : Fin (n+1) × B ↪ K)
    (R : Finset (Vec K (n+1))) (half : Fintype.card (Vec K (n+1)) = 2 * R.card)
    (hc : Fintype.card B = 2^d) (hK : Fintype.card K = 2^(2*d)) :
    GridLaw (n+1) d (fun v : R => graph E v) (draw E) (fun v : R => read E v) := by
  have ep : price d = 2 / (Fintype.card K:ℝ) := by
    rw [price, hK, Nat.cast_pow, Nat.cast_ofNat]
  refine ⟨full E, fun a => on_graph E a, ?_, ?_, moved_variance E R half hc⟩
  · intro p
    rw [ep]
    exact point_bound E R half p
  · intro M len disj
    unfold internalRate
    rw [ep, ← sum_div, sum_comm, div_le_iff₀ (by positivity)]
    have h := sum_le_sum (s := univ) (fun o _ => query_bound E o M len disj R half)
    rw [sum_const, nsmul_eq_mul, card_univ, mul_comm] at h
    exact h


end
end Flagship.Tuned
