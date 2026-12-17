import LiftPower

/-!
# One spare graph contains enough disjoint cliques with probability at least three quarters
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


theorem crowd_lower (hΔ : 2 ≤ Δ) (hn : 4*(Δ+1) ≤ n)
    (hk : 2*(k*(Δ+1)) ≤ n) (x : ℝ) :
    chunk n (x/2) ≤ wedge (Δ+1) * crowd n k (Δ+1) (sprinkleRate n (Δ+1) x) := by
  have hn' : 0 < n := by omega
  have ht := binomial_room hk hn
  have h := rate_pos hn' (x/2)
  rw [crowd,sprinkle_pow hΔ hn']
  refine le_trans (b:=((n:ℝ)^Δ)⁻¹ * rate n (x/2) * (n:ℝ)^(Δ+1)) ?_ ?_
  · rw [chunk,pow_succ]
    field_simp
    exact le_rfl
  rw [mul_left_comm]
  linarith [mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ ((n:ℝ)^Δ)⁻¹ * rate n (x/2))]

theorem chunk_advantage (hx : 0 < x) (hx' : x < 1) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, wedge d * (2*((oneSize n d x:ℝ)*d*Real.log n+3)) ≤
      chunk n (x/2) := by
  have hy : 0 < x/2 := by positivity
  have hw := wedge_pos d
  filter_upwards [log_small hy (12*wedge d*d*d),chunk_bounds hd hx',
    (chunk_grows (show x/2 < 1 by linarith)).eventually_ge_atTop (12*wedge d),
    eventually_gt_atTop (0:ℕ)] with n hh hk hc hn
  have he : chunk n x * (n:ℝ)^(x/2) = chunk n (x/2) := by
    rw [chunk_eq hn,chunk_eq hn,←Real.rpow_add (by positivity),show 1-x+x/2=1-x/2 by ring]
  have hp : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have h₀ := mul_le_mul_of_nonneg_left hh
    (show 0 ≤ chunk n x by unfold chunk rate;positivity)
  rw [he] at h₀
  linarith [mul_le_mul_of_nonneg_right hk.2
    (show 0 ≤ wedge d*d*Real.log n by positivity)]

theorem sprinkle_bounds (hΔ : 2 ≤ Δ) (hx : 0 < x) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ sprinkleRate n (Δ+1) x ∧
      sprinkleRate n (Δ+1) x ≤ 1 ∧ sprinkleRate n (Δ+1) x ≤ critical n Δ := by
  filter_upwards [eventually_ge_atTop (Δ+1),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with n hn hh
  have hn' : 0 < n := by omega
  have h : 0 < exponent (Δ+1) := by unfold exponent;positivity
  unfold sprinkleRate
  refine ⟨(rate_pos hn' _).le,rate_le_one hn' (by positivity),?_⟩
  rw [rate_add hn']
  exact (mul_le_of_le_one_right (rate_pos hn' _).le (rate_le_one hn' (by positivity))).trans
    (root_lower hΔ hn hh)

theorem plenty (hΔ : 2 ≤ Δ) (hx : 0 < x) (hx' : x < 1) :
    ∀ᶠ n : ℕ in atTop, packError n (Δ+1) (oneSize n (Δ+1) x)
          (sprinkleRate n (Δ+1) x) ≤ 1/4 := by
  have hd : 0 < Δ+1 := Nat.succ_pos Δ
  have ht := (fade_zero Δ).const_mul ((2:ℝ)^(Δ+1))
  rw [mul_zero] at ht
  filter_upwards [chunk_residue hx hd hx',chunk_advantage hx hx' hd,sprinkle_bounds hΔ hx,
    overlap_eventually hΔ,ht.eventually_le_const (by norm_num : (0:ℝ) < 1/2),
    eventually_ge_atTop (4*(Δ+1))] with n hk ha hp ho ht hn
  have hn' : 0 < n := by omega
  refine reserve_quarter hd (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) hk.1) hn' hp.1 hp.2.1 (rate_pos hn' _).le
    (ho _ hp.1 hp.2.2) ht ?_
  exact le_of_mul_le_mul_left (ha.trans (crowd_lower hΔ hn hk.1 x)) (wedge_pos _)


end
end Flagship.Containers.Routing.Universality.Pivot
