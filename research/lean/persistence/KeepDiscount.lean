import KeepCorners

/-!
# A sharp lower comparison from an upper bound on deletion probabilities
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

theorem controlled (hr : ∀ E ∈ H, E.card ≤ k+1)
    (hp : Valid p) (hm : ∀ v, p v ≤ d) (hd : 0 < d) (hd' : d ≤ 1) :
    admissible H p (fun v => p v * discount d k) := by
  intro E he u hu S hs
  apply boxed (fun v => (hp v).1) hm hd hd'
  have hh := card_le_card hs
  rw [card_erase_of_mem hu] at hh
  have := hr E he
  omega

theorem boxed_lower (hb : Based H W) (hr : ∀ E ∈ H, E.card ≤ k+1)
    (hz : ∀ v, 0 ≤ z v) (hp : Valid p) (hw : ∀ v, 0 ≤ w v)
    (hm : ∀ v, p v ≤ d) (hd : 0 < d) (hd' : d ≤ 1) :
    discount d k ^ 2 * cubic H W z p w ≤ gap H W z p w := by
  have hq (v : V) : 0 ≤ p v * discount d k :=
    mul_nonneg (hp v).1 (div_nonneg (Transversal.activity_nn hd.le hd' k) hd.le)
  have ht := (layer_le H W hz (fun v => mul_nonneg (hz v) (hq v))
    (fun v => mul_nonneg (hw v) (hp v).1) 2).trans (sandwich hb hz hp hw hq
      (controlled hr hp hm hd hd')).1
  rw [leading]
  have he := layer_scale H W z (fun v => z v * p v) (fun v => w v * p v) (discount d k) 1 2
  simp only [mul_one,mul_assoc] at he
  rwa [←he]

end
end Flagship.Containers.Routing.Persistence
