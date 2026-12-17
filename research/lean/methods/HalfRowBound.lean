import HalfMinimum

/-!
# An upper estimate from the minimum of independent rows
-/
namespace Flagship.Containers.Routing.Half
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S : Finset V}
variable {q p K x y t a s δ : ℝ} {m k n r : ℕ}


open Real

theorem excess (hm : 0 < m) :
    trial m (fun i => max ((i:ℝ)-(m:ℝ)/2) 0) ≤ √m/2 := by
  have hs : 0 < √(m:ℝ) := sqrt_pos.mpr (by positivity)
  let b : ℝ := 1 / √m
  have hb : 0 < b := by unfold b;positivity
  have he : -(2*(-b)*0)+(m:ℝ)*(-b)^2/2 = 1/2 := by
    rw [neg_sq,show b^2 = 1/m by unfold b; rw [div_pow,sq_sqrt (by positivity),one_pow]]
    field_simp
    ring
  have hz := mgf m 0 (-b)
  rw [he] at hz
  let f : ℕ → ℝ := fun i => max ((i:ℝ)-(m:ℝ)/2) 0
  have h (i : ℕ) :
      (2*b) * f i ≤ exp (-1) * exp (2*(-b)*((m:ℝ)/2-0-i)) := by
    rw [←exp_add,show -1+2*(-b)*((m:ℝ)/2-0-i) = 2*b*(i-(m:ℝ)/2)-1 by ring]
    unfold f
    rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ 2*b),mul_zero]
    exact max_le (by linarith [Real.add_one_le_exp (2*b*(i-(m:ℝ)/2)-1)]) (exp_pos _).le
  have hu := trial_mono h m
  rw [trial_scale,trial_scale] at hu
  have ht := hu.trans (mul_le_mul_of_nonneg_left hz (exp_pos _).le)
  rw [←exp_add] at ht
  have h1 : 2*b*trial m f ≤ 1 := ht.trans (exp_le_one_iff.mpr (by norm_num))
  change trial m f ≤ _
  unfold b at h1
  field_simp at h1
  linarith

theorem over_min [Fintype V] [Nonempty V] (hm : 0 < m) (hy : 0 ≤ y)
    (ha : a ≤ (m:ℝ)/2) :
    mean m ({univ} : Graph V) y ≤
      y * (a + ((m:ℝ)/2-a) * (1-rare m a) ^ Fintype.card V + √m/2) := by
  obtain ⟨v,hv⟩ := (univ_nonempty : (univ : Finset V).Nonempty)
  have h := law_mono (W := (univ : Finset (V × Fin m))) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    (fun Z _ => bound_row hm hy univ_nonempty hv ha Z)
  rw [law_scale,law_add',law_plus,law_const] at h
  have h₁ := independent (univ : Finset V) m (passes a)
  rw [passes_eq,univ_product_univ,card_univ] at h₁
  rw [h₁,one_trial v (fun i => max ((i:ℝ)-(m:ℝ)/2) 0) m] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith [excess hm]) hy)

theorem all_rare (m r : ℕ) (a : ℝ) :
    (1-rare m a)^r ≤ exp (-(r*rare m a)) := by
  rw [←mul_neg,exp_nat_mul]
  exact pow_le_pow_left₀ (sub_nonneg.mpr (rare_bounds m a).2)
    (by linarith [Real.add_one_le_exp (-rare m a)]) _

end
end Flagship.Containers.Routing.Half
