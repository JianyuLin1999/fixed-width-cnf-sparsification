import RateSample

/-!
# Controlling the finite sampling error
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
namespace Design

variable {n m : ℕ} {W : ℝ}

variable {b k p a L h t : ℝ}

theorem tilt_floor (hN : 0 ≤ L) (hh : 0 ≤ h)
    (hk : p * L = k) (he : k * p ≤ 1) (ha : h * k = a) :
    k*(a/2 + 1) - 1 ≤ tilt p h a L := by
  have hs : h*p^2*L*(L-1) = a*k - h*p^2*L := by
    rw [←ha,←hk]
    ring
  rw [tilt,hk,hs]
  linarith only [he,show 0 ≤ h*p^2*L by positivity]

theorem sampled_loss (hn : 0 < n) (hm : 1 < m) (hk : 0 ≤ k) (hk' : k ≤ n)
    (hq : k^2 ≤ n) (ha : charge m * k = a) (he : t*L = k*exp a) :
    Dloss (network n m) univ (mass n m L) t ≤ t*L - (k*(a/2 + 1) - 1) := by
  let p := k / n
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1 := (div_le_one (by positivity : 0 < (n : ℝ))).mpr hk'
  have hpn : p * n = k := div_mul_cancel₀ _ (by positivity)
  have hs : k * p ≤ 1 := by
    rw [show p = k/n from rfl,←mul_div_assoc,←sq]
    exact (div_le_one (by positivity : 0 < (n : ℝ))).mpr hq
  have hh : 0 ≤ charge m :=
    one_div_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast hm.le))
  have he' : t*L = n*(p*exp a) := by rw [←mul_assoc,mul_comm (n:ℝ),hpn,he]
  exact (sample hn hm hp hp' he').trans
    (sub_le_sub_left (tilt_floor (by positivity) hh hpn hs ha) _)

end Design
end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
