import KeepLower

/-!
# The cubic coefficient detects the loss even with zero weights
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

theorem cubic_nn (H : Graph V) (W : Finset V) (hz : ∀ v, 0 ≤ z v)
    (hh : ∀ v, 0 ≤ h v) (hw : ∀ v, 0 ≤ w v) : 0 ≤ cubic H W z h w :=
  sum_nonneg fun Z _ => mul_nonneg (Rounding.product_nn hz Z)
    (mul_nonneg (charge_nn _ hh hw) (sum_nonneg fun R _ => Rounding.product_nn hh R))

theorem support (hb : Based H W) (hz : ∀ v, 0 ≤ z v) (hp : Valid p) (hw : ∀ v, 0 ≤ w v) :
    gap H W z p w = 0 ↔ cubic H W z p w = 0 := by
  constructor
  · intro h
    have hr : ∀ E ∈ H, E.card ≤ W.card+1+1 :=
      fun E he => (card_le_card (hb E he).2).trans (by omega)
    have h₀ := cubic_lower hb (by omega : 0 < W.card+1) hr hz hp hw
    refine le_antisymm ?_ (cubic_nn _ _ hz (fun v => (hp v).1) hw)
    by_contra! ht
    exact ((h₀.trans h.le).not_gt (mul_pos (by positivity) ht))
  intro h
  have hh := cubic_upper hb hz hp hw
  have ht := hh.1.trans hh.2
  rw [h,zero_mul] at ht
  exact le_antisymm ht (sub_nonneg.mpr (upper hb hz hp hw))

theorem cubic_scale (H : Graph V) (W : Finset V) (z p w : V → ℝ) (t : ℝ) :
    cubic H W z (fun v => t * p v) w = t^3 * cubic H W z p w := by
  rw [leading,leading,pow_succ]
  have he (f : V → ℝ) : (fun v => f v * (t * p v)) = (fun v => f v * p v * t) :=
    funext fun v => by ring
  rw [he z,he w,layer_scale]

theorem same_ray (hb : Based H W) (hz : ∀ v, 0 ≤ z v) (hw : ∀ v, 0 ≤ w v)
    (ht : 0 < t) (hp : Valid (fun v => t * h v)) :
    gap H W z (fun v => t * h v) w = 0 ↔ cubic H W z h w = 0 := by
  rw [support hb hz hp hw,cubic_scale,mul_eq_zero,or_iff_right (pow_ne_zero 3 ht.ne')]

end
end Flagship.Containers.Routing.Persistence
