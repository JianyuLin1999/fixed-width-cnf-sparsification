import HitComparison

/-!
# Asymptotic form of the path comparison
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

open OrderLaw
variable {R Q : Finset (Host n)}

theorem exposure_floor (hΔ : 2 ≤ Δ) (hn : Δ+1 ≤ n)
    (hq : 0 ≤ q) (hq' : exposure n Δ q = Real.log n + y) (hl : 1 ≤ Real.log n + y) :
    rate n (exponent (Δ+1)) ≤ q := by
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
  exact h₂

theorem cheap (hΔ : 2 ≤ Δ) (x a : ℝ) :
    ∀ᶠ n : ℕ in atTop, budgetRate n Δ a ≤ spare n Δ a * window n Δ x := by
  filter_upwards [window_bounds hΔ x,eventually_ge_atTop (Δ+1),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1-x)]
    with n hw hn hl
  rw [budget_eq (by omega),mul_comm]
  apply mul_le_mul_of_nonneg_left
  · apply exposure_floor hΔ hn hw.1 hw.2.2.2
    change 1-x ≤ Real.log n at hl
    linarith
  unfold spare rate; positivity

theorem late_fixed (hΔ : 2 ≤ Δ) (hxy : x < y) :
    let a := breakPoint (Δ+1)
    ∀ᶠ n : ℕ in atTop, lateRate n Δ ≤ noneLeft n Δ (window n Δ y) +
      (spare n Δ a * (((Δ+1).choose 2:ℝ) * avgZ n Δ (window n Δ x)) +
        avgZ n Δ (window n Δ x) - avgZ n Δ (window n Δ y)) +
      (deficitRate n Δ (oneSize n (Δ+1) a) (window n Δ x) + 2 * slack n) := by
  intro a
  have hd : 0 < Δ+1 := by omega
  obtain ⟨ha,ha'⟩ := breakPoint_range (show 3 ≤ Δ+1 by omega)
  obtain ⟨D,b,hb⟩ := sublinear_plan hΔ (preparation _)
  filter_upwards [hb,chunk_bounds hd ha',chunk_residue ha hd ha',
    sprinkle_bounds hΔ ha,plenty hΔ ha ha',window_bounds hΔ x,window_bounds hΔ y,
    reserve_space hΔ ha hxy,cheap hΔ x a,eventually_gt_atTop (0:ℕ)]
      with n h hs ht hp hw hx hy hu hq hn
  obtain ⟨t,he⟩ := ht.2
  refine compare hx.1 ?_ hu hy.2.2.1 ?_ hq ?_
  · rw [budget_eq hn]; unfold spare rate; positivity
  · unfold spare rate; positivity
  exact boost hn h he (by rw [mul_comm]; exact hs.1) hp.1 hp.2.1 hw le_rfl
    (le_trans (le_add_of_nonneg_left hx.1) (le_trans hu hy.2.2.1))

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
