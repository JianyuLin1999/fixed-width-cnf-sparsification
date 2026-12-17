import LastAllRates

/-!
# Multiplicative deviations for every bounded number of omitted vertices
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

namespace Hit.Last
open OrderLaw Twins
variable {R Q : Finset (Host n)} {σ : Fin m ↪ Fin n} {τ : Fin (m+1) ↪ Fin n}


theorem cdf_left (h : ℕ) (he : 0 < ε) :
    ∃ x, ∀ s ≤ h, ∀ y ≤ x, cdf s y < ε := by
  obtain ⟨x,hx⟩ := ((lower_cut h).eventually_lt_const he).exists
  refine ⟨x,fun s hs y hy => (cdf_inc s hy).trans_lt (lt_of_le_of_lt ?_ hx)⟩
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hs))
    fun _ _ _ => by unfold poissonOne monoTerm; positivity

theorem cdf_right (he : 0 < ε) :
    ∃ x, ∀ s : ℕ, ∀ y ≥ x, 1-ε < cdf s y := by
  obtain ⟨x,hx⟩ := (Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const he).exists
  refine ⟨x,fun s y hy => lt_of_lt_of_le ?_ (cdf_inc s hy)⟩
  have hh : cdf 0 x ≤ cdf s x :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega : 0+1 ≤ s+1))
      fun _ _ _ => by unfold poissonOne monoTerm; positivity
  rw [cdf,none_law,coveredLaw] at hh
  change Real.exp (-x) < ε at hx
  linarith [Real.add_one_le_exp (-Real.exp (-x))]

theorem crit_scaled (hΔ : 2 ≤ Δ) (hn : Δ+1 ≤ n) (u : ℝ) :
    scaled n Δ (u*critical n Δ) = (u^((Δ+1).choose 2)-1)*Real.log n := by
  have hl : 0 < (n-1).choose Δ := Nat.choose_pos (by omega)
  rw [scaled,exposure,mul_pow,crit_pow (by omega) hΔ,meanUnit,
    mul_left_comm,mul_div_cancel₀ _ (by positivity)]
  ring

theorem separate (hΔ : 2 ≤ Δ) (he : 0 < ε) (he' : ε < 1) (x y : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, 0 ≤ p →
      (p ≤ (1-ε)*critical n Δ → scaled n Δ p ≤ x) ∧
      ((1+ε)*critical n Δ ≤ p → y ≤ scaled n Δ p) := by
  have hb : 0 < (Δ+1).choose 2 := Nat.choose_pos (by omega)
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (Δ+1),ht.eventually (eventually_ge_atTop (-x/ε)),
    ht.eventually (eventually_ge_atTop (y/ε))] with n hn hx hy
  change -x/ε ≤ Real.log n at hx
  change y/ε ≤ Real.log n at hy
  rw [div_le_iff₀ he] at hx hy
  have hl := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast show 1 ≤ n by omega)
  intro p hp
  constructor
  · intro hu
    apply (scaled_inc hp hu n Δ).trans
    rw [crit_scaled hΔ hn]
    have h := pow_le_of_le_one (show 0 ≤ 1-ε by linarith) (by linarith) hb.ne'
    linarith [mul_le_mul_of_nonneg_right h hl]
  · intro hu
    apply le_trans _ (scaled_inc (mul_nonneg (by linarith) (crit_nn (by omega) _)) hu n Δ)
    rw [crit_scaled hΔ hn]
    have h := le_self_pow₀ (show 1 ≤ 1+ε by linarith) hb.ne'
    linarith [mul_le_mul_of_nonneg_right h hl]


end Hit.Last

end
end Flagship.Containers.Routing.Universality.Pivot
