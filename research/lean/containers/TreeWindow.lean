import TreeEquality

/-!
# Lower-tail estimates in the logarithmic sampling window
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

theorem coin_intensity (W : Finset V) (a : ℝ) (f : Finset V → ℝ) :
    coin W (chance a) f = law W a f := by
  induction W using Finset.induction_on generalizing f with
  | empty => simp [coin,law,op]
  | @insert v W hv ih => rw [coin_insert hv,law_insert hv,ih,ih]

theorem transversal_probability [Fintype V] (hm : 0 < m) (hw : W.Nonempty) (ht : 0 ≤ t) :
    coin (W ×ˢ univ) (chance (t/m)) (okay (blow {W} m)) =
    Real.exp (-(rateCurve W.card t)) := by
  have hb := transversal_rank W hw m
  obtain ⟨hp,he⟩ := log_okay (fun E h => (hb E h).1) (show 0 ≤ t/m by positivity) (W ×ˢ univ)
  rw [coin_intensity,←transversal_loss hm hw ht,←he,Real.exp_log hp]

theorem rate_upper (hr : 2 ≤ r) (ht : Real.log r ≤ t) :
    rateCurve r t ≤ t-Real.log r + Real.log 2 := by
  have hr₁ : (1:ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  have hr₀ : (0:ℝ) < r := by linarith
  have ht₀ := (Real.log_pos hr₁).le.trans ht
  have hx : r * Real.exp (-t) ≤ 1 := by
    rw [Real.exp_neg,←div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    exact (Real.log_le_iff_le_exp hr₀).mp ht
  have h₁ : (chance t)^r ≤ Real.exp (-(r * Real.exp (-t))) := by
    rw [←mul_neg,Real.exp_nat_mul]
    apply pow_le_pow_left₀ (chance_nn ht₀)
    rw [chance]
    linarith [Real.add_one_le_exp (-Real.exp (-t))]
  have h₂ := chance_half (by positivity) hx
  unfold chance at h₂
  have h₃ : r * Real.exp (-t)/2 ≤ 1 - (chance t)^r := by linarith
  have hh := Real.log_le_log (by positivity) h₃
  rw [Real.log_div (by positivity) (by norm_num),
    Real.log_mul (by positivity) (by positivity),Real.log_exp] at hh
  unfold rateCurve
  linarith



end
end Flagship.Containers.Routing
