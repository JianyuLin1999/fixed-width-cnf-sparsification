import RateUpperOrder

/-!
# A two-point exponential estimate for selecting a class
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit.Design
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {n m : ℕ} {a b h k p t u x y z L C : ℝ}

theorem tilted (hp : 0 ≤ p) (hp' : p ≤ 1) (x : ℝ) :
    exp (p*(x+1-p)) ≤ 1 + p*exp x := by
  let y := p*(x+1-p)
  have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-y)) hp
  have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (p-y)) (sub_nonneg.mpr hp')
  have h₃ : 1 ≤ (1-p)*exp (p-y)+p*exp (x-y) := by
    linarith only [h₁,h₂,show (1-p)*(p-y+1)+p*(x-y+1)=1 by unfold y;ring]
  rw [Real.exp_sub,Real.exp_sub,←mul_div_assoc,←mul_div_assoc,←add_div,
    le_div_iff₀ (exp_pos _),one_mul] at h₃
  have h₄ : (1-p)*exp p ≤ 1 := by
    rw [←le_div_iff₀ (exp_pos p),one_div,←Real.exp_neg]
    linarith only [Real.add_one_le_exp (-p)]
  exact h₃.trans (add_le_add_left h₄ _)

def tilt (p h a l : ℝ) := p*l*(a+1-p)-h*p^2*l*(l-1)/2

theorem tilt_insert (hp : 0 ≤ p) (hp' : p ≤ 1) (a h x : ℝ) :
    exp (tilt p h a (x+1)) ≤ exp (tilt p h a x) +
      p*exp a*exp (tilt p h (a-h) x) := by
  have h₁ := mul_le_mul_of_nonneg_right (tilted hp hp' (a-h*p*x)) (exp_pos (tilt p h a x)).le
  rw [←Real.exp_add,add_mul,one_mul,mul_assoc p,←Real.exp_add] at h₁
  rw [mul_assoc p (exp a),←Real.exp_add,
    show tilt p h a (x+1) = p*(a-h*p*x+1-p)+tilt p h a x by unfold tilt; ring,
    show a+tilt p h (a-h) x = a-h*p*x+tilt p h a x by unfold tilt; ring]
  exact h₁

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit.Design
