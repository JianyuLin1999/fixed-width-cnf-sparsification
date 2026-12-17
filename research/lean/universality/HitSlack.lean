import HitRemoval

/-!
# Two independent reserves fit between distinct fixed window parameters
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

namespace Hit

theorem gap (hΔ : 2 ≤ Δ) (hn : Δ+1 ≤ n)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hp' : exposure n Δ p = Real.log n + x)
    (hq' : exposure n Δ q = Real.log n + y) (hl : 1 ≤ Real.log n + y)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hh : ((Δ+1).choose 2:ℝ)*a*(Real.log n+y) ≤ y-x) :
    p + rate n (exponent (Δ+1))*a ≤ q := by
  have hn' : 0 < n := by omega
  have hb : 0 < (Δ+1).choose 2 := Nat.choose_pos (by omega)
  have h₁ : (0:ℝ) < (n-1).choose Δ := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h₂ : rate n (exponent (Δ+1)) ≤ q := by
    apply (pow_le_pow_iff_left₀ (rate_pos hn' _).le hq hb.ne').mp
    apply le_of_mul_le_mul_left _ h₁
    rw [rate_pow hn']
    have ht : ((n-1).choose Δ:ℝ) ≤ (n:ℝ)^Δ := by
      exact_mod_cast (Nat.choose_le_pow _ Δ).trans (Nat.pow_le_pow_left (Nat.sub_le n 1) _)
    rw [←hq'] at hl
    exact le_trans ((mul_inv_le_one_of_le₀ ht (by positivity))) hl
  have h₃ : p ≤ (1-a)*q := by
    apply (pow_le_pow_iff_left₀ hp (mul_nonneg (by linarith) hq) hb.ne').mp
    apply le_of_mul_le_mul_left _ h₁
    rw [mul_pow,mul_left_comm _ ((1-a)^_)]
    have hu := one_add_mul_le_pow (show -2 ≤ -a by linarith) ((Δ+1).choose 2)
    rw [←sub_eq_add_neg] at hu
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (by positivity))
    change exposure n Δ p ≤ _ * exposure n Δ q
    rw [hp',hq']
    linarith
  linarith [mul_le_mul_of_nonneg_right h₂ ha]

def spare (n Δ : ℕ) (x : ℝ) :=
  Universality.scale n * rate n (x/(2*((Δ+1).choose 2:ℝ))) + rate n (margin (Δ+1))

theorem spare_vanish (hΔ : 2 ≤ Δ) (ha : 0 < a) :
    Tendsto (fun n => spare n Δ a) atTop (𝓝 0) := by
  have hb : 0 < (Δ+1).choose 2 := Nat.choose_pos (by omega)
  simpa only [spare,add_zero] using (scale_vanish
    (show 0 < a/(2*((Δ+1).choose 2:ℝ)) by positivity)).add
      (rate_vanish (margin_pos (show 3 ≤ Δ+1 by omega)))

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
