import CountLaw
import RepairStability

/-!
# From multiplicity of pure optima to the deficit at every positive time
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}

open Dyad.Exact.Edit

/-- The same price and graph work at every positive sampling time. -/
theorem deficit_of_count (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (hn : (2:ℝ)^(T-δ) ≤ ((optimumCovers H W w T).card:ℝ)) (ht : 0 < t) :
    slack H W w t T ≤ 72*(t^2+4*t)*δ := by
  have hh := lt_of_lt_of_le (by positivity : (0:ℝ) < (2:ℝ)^(T-δ)) hn
  obtain ⟨A,hA⟩ := card_pos.mp (show 0 < (optimumCovers H W w T).card by exact_mod_cast hh)
  have hp := mem_optimumCovers.mp hA
  have hm := Dyad.Exact.Edit.upper hr hw ht hp.2.2
  rw [sites_price,hp.2.1] at hm
  have he := mul_le_mul_of_nonneg_left (edit_of_count hw hr hc hn) (upperRate_pos ht).le
  unfold slack
  unfold upperRate at hm he
  linarith only [hm,he]

theorem edit_at_integer (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w (m+s))
    (hn : 2^m ≤ (optimumCovers H W w (m+s)).card) : rho H w W ≤ 72*s := by
  refine edit_of_count hw hr hc ?_
  rw [add_sub_cancel_right,Real.rpow_natCast]
  exact_mod_cast hn

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
