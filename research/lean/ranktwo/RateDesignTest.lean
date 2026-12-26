import RateDesignPrices
import RateDesignTilt
import RateDesignValid

/-!
# Combining the two prices and the sampling estimate
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
namespace Design

variable {n m : ℕ} {W : ℝ}

variable {t C k a L : ℝ}

theorem ValidLower.test (h : ValidLower t C) (ht : 0 < t) (hc : 0 ≤ C)
    (hm : 4 ≤ m) (hw : 0 < L) (hk : 0 ≤ k) (ha : charge m * k = a)
    (he : t*L = k*exp a) :
    C*(L - (m:ℝ)/4 - 1/16) ≤
      (t*L - (k*(a/2+1) - 1)) - (t - rebate t)*(L - (m:ℝ)/2 - (1/16)/2) := by
  obtain ⟨n,hn,hx,hd⟩ := exists_size L (max k (k^2))
  obtain ⟨hf,hr⟩ := prices_at hn hm hw hd le_rfl
  have hs := sampled_loss hn (show 1 < m by omega) hk
    ((le_max_left _ _).trans hx.le) ((le_max_right _ _).trans hx.le) ha he
  have hb := h.floor ht (rank n m) (mass_pos hn (by omega) hw) hf
  exact ((mul_le_mul_of_nonneg_left hr hc).trans hb).trans (sub_le_sub hs le_rfl)

/-- Test at mass `(m-1)z` with expected sample size `(m-1)a`. -/
theorem ValidLower.finite {z : ℝ} (h : ValidLower t C) (ht : 0 < t) (hc : 0 ≤ C)
    (hm : 4 ≤ m) (ha : 0 < a) (hz : 0 < z)
    (he : t*z = a*exp a) (hb : rebate t*z = a) :
    ((m:ℝ)-1)*(C*(z-1/4) - ((t-rebate t)-a^2)/2) ≤
      1 + 17*(t-rebate t)/32 + 5*C/16 := by
  have hm' : 0 < (m:ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  have hv : charge m * (((m:ℝ)-1)*a) = a := by unfold charge; field_simp
  have hx : t*(((m:ℝ)-1)*z) = ((m:ℝ)-1)*a*exp a := by
    rw [mul_left_comm,he,mul_assoc]
  have hs := h.test ht hc hm (by positivity) (by positivity) hv hx
  have hy : ((m:ℝ)-1)*(rebate t*z) = ((m:ℝ)-1)*a := by rw [hb]
  linarith only [hs,hy]

end Design
end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
