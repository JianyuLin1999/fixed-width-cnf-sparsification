import SquareTail

/-!
# A quadratic exponent and the full price in a rank-only range
-/
namespace Flagship.Containers.Routing.Square
open Finset Function Fragments Sprinkle
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S : Finset V}
variable {q p K x y t a s δ b u c z : ℝ} {m k n r i h : ℕ}


theorem quadratic (hh : 12 ≤ h) (hr : ∀ E ∈ H, E ⊆ W ∧ E.card ≤ 2^h*h)
    (hq : 0 < q) (hp : 512*h*q ≤ p) (hu : p ≤ 1) (hw : Heavy q y H) :
    coin W p (okay H) ≤ Real.exp (-min ((p/(1024*q))^2) (p*y/(4*q))) := by
  let l := ⌊p/(512*q)⌋₊
  have hh' : h ≤ l := Nat.le_floor ((le_div_iff₀ (by positivity)).mpr (by linarith))
  have h₀ : 0 ≤ p/(512*q) := le_trans (by positivity) ((le_div_iff₀
    (by positivity)).mpr (show (h:ℝ)*(512*q) ≤ p by linarith))
  have hl : (l:ℝ) ≤ p/(512*q) := Nat.floor_le h₀
  have h₁ := (le_div_iff₀ (by positivity)).mp hl
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
  have h₂ : p/(512*q) < (l:ℝ)+1 := Nat.lt_floor_add_one _
  have h₃ : p/(1024*q) ≤ (l:ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [(div_lt_iff₀ (by positivity)).mp h₂]
  have hr' : ∀ E ∈ H, E ⊆ W ∧ E.card ≤ 2^l*l :=
    fun E he => ⟨(hr E he).1,(hr E he).2.trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hh') hh')⟩
  have hp' : 0 ≤ p := le_trans (by positivity) hp
  refine (tail (hh.trans hh') hr' hq (by linarith : 512*l*q ≤ p) hu hw).trans ?_
  exact Real.exp_le_exp.mpr (neg_le_neg (min_le_min (pow_le_pow_left₀ (by positivity) h₃ _) le_rfl))

theorem full (hh : 12 ≤ h) (hr : ∀ E ∈ H, E ⊆ W ∧ E.card ≤ 2^h*h)
    (hq : 0 < q) (hp : 512*h*q ≤ p) (hu : p ≤ 1) (hw : Heavy q y H)
    (hy : 262144*q*y ≤ p) :
    coin W p (okay H) ≤ Real.exp (-(p*y/(4*q))) := by
  have hp' : 0 ≤ p := le_trans (by positivity) hp
  have hl : p*y/(4*q) ≤ (p/(1024*q))^2 := by
    field_simp
    linarith [mul_le_mul_of_nonneg_left hy hp']
  simpa only [min_eq_right hl] using quadratic hh hr hq hp hu hw

theorem logarithmic (hh : 12 ≤ h) (hr : ∀ E ∈ H, E ⊆ W ∧ E.card ≤ 2^h*h)
    (hq : 0 < q) (hp : 512*h*q ≤ p) (hu : p ≤ 1)
    (hw : Heavy q (4*δ*q*W.card) H) (hy : 2048*δ*q*W.card ≤ (h:ℝ)) :
    coin W p (okay H) ≤ Real.exp (-(δ*p*W.card)) := by
  have h₀ := mul_le_mul_of_nonneg_left hy (show 0 ≤ 512*q by positivity)
  refine (full hh hr hq hp hu hw (by linarith)).trans_eq ?_
  congr 2
  field_simp

end
end Flagship.Containers.Routing.Square
