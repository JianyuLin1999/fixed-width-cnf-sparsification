import HitLog

/-!
# Deleting a sublinear set within any fixed gap in the window parameter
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

theorem after_removing (hΔ : 2 ≤ Δ) (hn : 2 ≤ n) (hN : Δ+1 ≤ n-k)
    (hk : (k:ℝ) ≤ a*n) (ha : 0 < a)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hp' : exposure (n-k) Δ p = Real.log (n-k:ℕ) + x)
    (hq' : exposure n Δ q = Real.log n + y)
    (hh : 2*a*Δ*(Real.log n+y) ≤ y-x) : p ≤ q := by
  have hl := Real.log_le_log (show (0:ℝ) < (n-k:ℕ) by
    exact_mod_cast (show 0 < n-k by omega)) (show ((n-k:ℕ):ℝ) ≤ n by
      exact_mod_cast Nat.sub_le n k)
  have hc := centre_lower hn (by omega : k < n) hk ha Δ
  apply (pow_le_pow_iff_left₀ hp hq (Nat.choose_pos (show 2 ≤ Δ+1 by omega)).ne').mp
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Nat.choose_pos
    (show Δ ≤ n-k-1 by omega)) : (0:ℝ) < (n-k-1).choose Δ)
  have hu := mul_le_mul_of_nonneg_right hc (pow_nonneg hq ((Δ+1).choose 2))
  rw [←hq'] at hh
  unfold exposure at *
  linarith

theorem window_removed (hΔ : 2 ≤ Δ) (ha : 0 < a) (ha' : a < 1) (hxy : x < y) :
    ∀ᶠ n : ℕ in atTop,
      window (n-oneSize n (Δ+1) a) Δ x ≤ window n Δ y := by
  have hd : 0 < Δ+1 := by omega
  have h := (log_vanish ha y).const_mul (2 * (3*((Δ+1:ℕ):ℝ))*Δ)
  rw [mul_zero] at h
  have hm := leftover ha ha' hd
  filter_upwards [eventually_ge_atTop 2,hm.eventually_ge_atTop (Δ+1),
    hm.eventually (window_bounds hΔ x),window_bounds hΔ y,chunk_bounds hd ha',
    h.eventually_le_const (sub_pos.mpr hxy)] with n hn hN hp hq hk hh
  refine after_removing hΔ hn hN (a:=3*((Δ+1:ℕ):ℝ)*rate n a) ?_
    (mul_pos (by positivity) (rate_pos (by omega) _))
    hp.1 hq.1 hp.2.2.2 hq.2.2.2 ?_
  · simpa only [chunk,mul_assoc,mul_comm,mul_left_comm] using hk.2
  linarith

theorem factor_mono (hp : 0 ≤ p) (hq : p ≤ q) (hu : q ≤ 1) (n d : ℕ) :
    factorFailure n d q ≤ factorFailure n d p := by
  refine coin_decreasing hp hq hu ?_ _
  intro G H h
  refine mark_order (mt ?_)
  rintro ⟨M,hM,hN⟩
  exact ⟨M,⟨hM.1,hM.2.trans h⟩,hN⟩

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
