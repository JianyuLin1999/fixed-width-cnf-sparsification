import ConfidenceFinal

/-!
# Explicit Bernoulli coordinates and the uniform specialization
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}

def independent_probability (W : Finset V) (H : Graph V) (p : V → ℝ) :=
  ∑ X ∈ W.powerset, ((∏ v ∈ X, p v) * (∏ v ∈ W \ X, (1-p v))) * okay H X

theorem law_formula (W : Finset V) (H : Graph V) (w : V → ℝ) (t : ℝ) :
    survive H W w t = independent_probability W H (fun v => 1-Real.exp (-(t*w v))) := by
  unfold independent_probability survive mean
  rw [mul_sum]
  apply sum_congr rfl
  intro X hx
  rw [←mul_assoc]
  congr 1
  have hh := sum_sdiff (mem_powerset.mp hx) (f:=w)
  rw [←hh,mul_add,neg_add,Real.exp_add,mul_assoc,mul_comm]
  simp only [mul_sum,←sum_neg_distrib,Real.exp_sum,sub_sub_cancel]
  congr 1
  rw [Profile.line,←prod_mul_distrib]
  refine prod_congr rfl fun v _ => ?_
  rw [odds,mul_sub,←Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]

theorem product_bound (hr : ranked H W r) (hw : ∀ v, 0 < w v)
    (hc : ∀ G, Covers G H → 1/2 ≤ Fragments.price w G) (hr' : 1 ≤ r)
    (ht : 0 ≤ t) (he : 0 < ε) (hx : threshold r ε ≤ t) :
    independent_probability W H (fun v => 1-Real.exp (-(t*w v))) ≤ ε := by
  rw [←law_formula]
  exact confidence hr hw (lower hw hc) hr' ht he hx

theorem bernoulli (hr : ranked H W r) (hq : 0 < q)
    (hc : ∀ G, Covers G H → 1/2 ≤ ∑ F ∈ G, q^F.card)
    (hr' : 1 ≤ r) (hp : 0 ≤ p) (hp' : p ≤ 1) (he : 0 < ε)
    (hx : q * threshold r ε ≤ p) :
    coin W p (okay H) ≤ ε := by
  have hs : Costly H (fun _ => q) (1/2) := by
    apply lower (fun _ => hq)
    simpa only [Fragments.price,prod_const]
  have hh := confidence hr (fun _ => hq) hs hr' (div_nonneg hp hq.le) he
    ((le_div_iff₀ hq).mpr (by linarith))
  rw [survive,Profile.constant_weight,div_mul_cancel₀ p hq.ne'] at hh
  refine (compare_coin hp hp' W ?_).trans hh
  intro X Y hxy
  by_cases hy : Legal H Y
  · have hu : Legal H X := fun E he hs => hy E he (hs.trans hxy)
    simp [okay,hy,hu]
  rw [okay,if_neg hy,okay]
  split <;> norm_num

end
end Flagship.Containers.Routing.Precision
