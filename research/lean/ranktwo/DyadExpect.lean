import DyadSwap
import DyadQuantities

/-!
# Replacement inequalities under the conditional sampling measure
-/
namespace Flagship.Containers.Routing.Precision.Dyad
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}
variable {σ θ η ρ θ₀ B₁ U₀ α₀ b₀ x₀ : ℝ} {y₀ : V}
open Real

theorem floor_le (hw : ∀ v, 0 < w v) (ht : 0 ≤ t) (hc : Costly H w T) :
    T * survive H W w t ≤ whole H W w t := by
  rw [survive,←Profile.times]
  apply Profile.monotone ht (fun v _ => (hw v).le)
  intro X _
  by_cases h : Legal H X
  · simpa only [okay,if_pos h,mul_one,one_mul] using hc _ (to_hits (residual_cover h))
  simp [okay,h]

theorem weighted_gap (hr : ranked H W 2) (ho : Loopless H)
    (hw : ∀ v, 0 < w v) (ht : 0 ≤ t) (hc : Costly H w T) (z : ℝ) :
    z * paid H W w t (fun v => w v * low H W w z v) ≤
      whole H W w t - T * survive H W w t := by
  rw [←paid_sum,←Profile.times,whole,survive,←Profile.times,←mean_sub]
  apply Profile.monotone ht (fun v _ => (hw v).le)
  intro X _
  by_cases h : Legal H X
  · simpa only [okay,if_pos h,mul_one,one_mul] using
      low_gap hr ho hw hc (to_hits (residual_cover h)) (block_site h W) z
  simp [okay,h]

theorem weighted_charge (hr : ranked H W 2) (ho : Loopless H)
    (hw : ∀ v, 0 < w v) (ht : 0 ≤ t) (hc : Costly H w T)
    (hp : 0 < p) (hp' : p ≤ 1) (hL : ∀ v ∈ W, deg H W w v ≤ L) :
    p * paid H W w t w ≤ whole H W w t - T * survive H W w t +
    p * freeSum H W w t + p^2 * (L * paid H W w t w) := by
  rw [←paid_sum,←available_sum,whole,survive,←Profile.times,←Profile.times,
    ←Profile.times,←Profile.times,←Profile.times,←mean_sub,←mean_add,←mean_add]
  apply Profile.monotone ht (fun v _ => (hw v).le)
  intro X _
  by_cases h : Legal H X
  · simpa only [okay,if_pos h,mul_one,one_mul] using two_charges hr ho hw hc
      (to_hits (residual_cover h)) (block_site h W) (block_sub _ _ _) hp hp' hL
  simp [okay,h]

theorem paid_eq (hb : Based H W) (ht : 0 < t) (hw : ∀ v, 0 < w v) :
    paid H W w t w = mean W w t (Profile.gradient H w t) := by
  rw [←velocity hb ht (fun v _ => hw v),←paid_sum]
  have e (X : Finset V) : okay H X * ∑ v ∈ blocked H W X, w v =
      -1 * gen W w (okay H) X := by
    rw [expand_paid,gen,Finset.mul_sum]
    exact sum_congr rfl fun v _ => by ring
  simp_rw [e]
  rw [Profile.times,neg_one_mul]

theorem speed_eq (hb : Based H W) (ht : 0 < t) (hw : ∀ v, 0 < w v) :
    speed H W w t = paid H W w t w / survive H W w t := by
  rw [paid_eq hb ht hw]
  rfl

theorem whole_le (hr : ranked H W 2) (ht : 0 < t) (hw : ∀ v, 0 < w v) :
    (1-1/t) * whole H W w t ≤ paid H W w t w := by
  rw [paid_eq hr.base ht hw, whole, Profile.weighted hr.base ht (fun v _ => hw v),
    ←Profile.times]
  refine Profile.monotone ht.le (fun v _ => (hw v).le) fun X hx => ?_
  simpa only [Nat.cast_ofNat,show (2:ℝ)/2=1 by norm_num] using
    tangent hr ht (fun v _ => hw v) hx

end
end Flagship.Containers.Routing.Precision.Dyad
