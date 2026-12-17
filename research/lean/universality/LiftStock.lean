import LiftInput

/-!
# The entire supply follows without a quantitative error term for perfect matchings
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


theorem extra_time (hΔ : 2 ≤ Δ) (he : 0 < ε) (hx : 0 < x) :
    ∀ᶠ n : ℕ in atTop, firstRate n Δ (ε/2) +
      (Universality.scale n : ℝ)*sprinkleRate n (Δ+1) x ≤ firstRate n Δ ε := by
  have hb : 0 < (Δ+1).choose 2 := Nat.choose_pos (by omega)
  have hy : 0 < x/(2*((Δ+1).choose 2:ℝ)) := by positivity
  filter_upwards [(scale_vanish hy).eventually_le_const
    (by positivity : 0 < ε/4),eventually_ge_atTop (Δ+1),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
      with n hn hh hl
  rw [sprinkleRate,rate_add (by omega),firstRate,firstRate]
  linarith [mul_le_mul hn (root_lower hΔ hh hl) (rate_pos (by omega) _).le
    (by positivity : 0 ≤ ε/4)]

theorem single_supply (hΔ : 2 ≤ Δ) (he : 0 < ε) (hx : 0 < x) (hx' : x < 1)
    (hc : CliqueInput Δ) (b : ℕ) :
    Tendsto (fun n => stockFailure n (Δ+1) b (rate n x) (firstRate n Δ ε))
      atTop (𝓝 0) := by
  have hd : 0 < Δ+1 := by omega
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro y hy
    filter_upwards [couple_rates hΔ he hx hx] with n hn
    refine hy.trans_le ?_
    change 0 ≤ stockFailure _ _ _ _ _
    unfold stockFailure
    conv_lhs => rw [←coin_fixed (pairs n) (firstRate n Δ ε) 0]
    exact coin_mono hn.1 hn.2.1 (fun G _ => mark_nonneg _)
  intro y hy
  filter_upwards [couple_rates hΔ he hx hx,couple_rates hΔ (half_pos he) hx hx,
    extra_time hΔ he hx,chunk_bounds hd hx',chunk_residue hx hd hx',
    sprinkle_bounds hΔ hx,plenty hΔ hx hx',
    big_trial hΔ he hx hx' hc (by positivity : 0 < y/64),
    slack_vanish.eventually_le_const (by positivity : 0 < y/4)]
      with n h₁ h₂ h₃ h₄ h₅ hp hb hf hs
  obtain ⟨t,ht⟩ := h₅.2
  have h₆ : rate n x * n ≤ oneSize n (Δ+1) x := by
    rw [mul_comm];exact h₄.1
  refine lt_of_le_of_lt
    (upgrade_stock (by omega) hd ht h₆ hp.1 hp.2.1 hb h₂.1 h₃ h₁.2.1 hf b) ?_
  linarith


end
end Flagship.Containers.Routing.Universality.Pivot
