import TreeLegal

/-!
# The sharp exponential curve and the logarithmic threshold with coefficient four thirds
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

theorem rate_lower (hr : 0 < r) (ht : 0 ≤ t) :
    t - Real.log r ≤ rateCurve r t := by
  have h₁ : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have hm := one_add_mul_le_pow (show -2 ≤ -Real.exp (-t) by linarith) r
  rw [←sub_eq_add_neg] at hm
  have h₂ : 1 - (chance t)^r ≤ r * Real.exp (-t) := by unfold chance; linarith
  have hh := Real.log_le_log (rate_domain hr ht) h₂
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp] at hh
  unfold rateCurve
  linarith

theorem exact_tree_tail (h : TreeModel H W r) (hr : Based H W)
    (hr' : 0 < r) (ha : 0 ≤ a) (hq : 0 < q) (ht : Heavy q y H) :
    law W a (okay H) ≤ Real.exp (-(rateCurve r (a/q) * y)) := by
  obtain ⟨G,hg,hm⟩ := tree_comparison h hr ha hq
  obtain ⟨hp,hlog⟩ := log_okay (fun E h => (hr E h).1) ha W
  rw [←Real.log_le_iff_le_exp hp,hlog,neg_le_neg_iff]
  exact (mul_le_mul_of_nonneg_left (ht G hg) (rate_nn hr' (by positivity))).trans hm

theorem tree_tail (h : TreeModel H W r) (hr : Based H W)
    (hr' : 2 ≤ r) (hq : 0 < q) (hd : 0 ≤ δ)
    (hp : (4/3)*Real.log r*q ≤ p) (hp' : p ≤ 1) (ht : Heavy q (4*δ*q*W.card) H) :
    coin W p (okay H) ≤ Real.exp (-(δ*p*W.card)) := by
  have hl : 0 < Real.log r := Real.log_pos (by exact_mod_cast (show 1 < r by omega))
  have hn : 0 ≤ p := le_trans (by positivity) hp
  have h₁ : p/(4*q) ≤ p/q - Real.log r := by field_simp; linarith
  have h₂ := h₁.trans (rate_lower (by omega : 0 < r) (by positivity))
  refine ((compare_coin hn hp' _ (f:=okay H) ?_).trans
    (exact_tree_tail h hr (by omega) hn hq ht)).trans ?_
  swap
  · rw [Real.exp_le_exp,neg_le_neg_iff]
    calc
      _ = p/(4*q)*(4*δ*q*W.card) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (by positivity)
  intro X Y hs
  by_cases hi : Legal H Y
  · simp [okay,hi,hi.mono hs]
  · simp only [okay,if_neg hi]; split <;> norm_num



end
end Flagship.Containers.Routing
