import EdgeSlope

/-!
# Positive Taylor remainders for two exponential polynomials
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {a b c d h k m p q r s t u x y z θ δ T : ℝ}

private def jet (a b c d h r s t x : ℝ) : ℝ :=
  (a+b*x+c*x^2/2+d*x^3/6+h*x^4/24)+exp x*(r+s*x+t*x^2/2)

private theorem jet_d (a b c d h r s t x : ℝ) :
    HasDerivAt (jet a b c d h r s t) (jet b c d h 0 (r+s) (s+t) t x) x := by
  have p := hasDerivAt_id' x
  have q := ((p.const_mul b).const_add a).add (((p.pow 2).const_mul c).div_const 2)
  have v := (q.add (((p.pow 3).const_mul d).div_const 6)).add (((p.pow 4).const_mul h).div_const 24)
  have u := ((p.const_mul s).const_add r).add (((p.pow 2).const_mul t).div_const 2)
  convert v.add ((hasDerivAt_exp x).mul u) using 1 <;> try rfl
  simp only [jet,Pi.pow_apply,Pi.add_apply]
  ring

private theorem jet_up (ha : 0 ≤ a+r)
    (hd : ∀ x, 0 ≤ x → 0 ≤ jet b c d h 0 (r+s) (s+t) t x) :
    ∀ x, 0 ≤ x → 0 ≤ jet a b c d h r s t x := by
  intro x hx
  exact up hx (by simpa [jet] using ha) (fun y _ => jet_d _ _ _ _ _ _ _ _ y) hd

theorem poly_low (hx : 0 ≤ x) :
    (1-x^2/6)*(2*exp x-1) ≤ (1+x+x^2/6)^2 := by
  have h : ∀ y, 0 ≤ y → 0 ≤ jet 6 6 7 6 2 (-6) 0 2 y := by
    apply jet_up (by norm_num)
    apply jet_up (by norm_num)
    apply jet_up (by norm_num)
    intro y hy
    norm_num [jet]
    positivity
  have := h x hx
  unfold jet at this
  linarith only [this]

theorem poly_high (hx : 0 ≤ x) :
    (1+x-x^2/3)*(2*exp x-1) ≤ (1+2*x+x^2/2)*(1+x+x^2/6) := by
  have h : ∀ y, 0 ≤ y → 0 ≤ jet 6 12 14 15 6 (-6) (-6) 4 y := by
    apply jet_up (by norm_num)
    apply jet_up (by norm_num)
    apply jet_up (by norm_num)
    apply jet_up (by norm_num)
    apply jet_up (by norm_num)
    intro y hy
    norm_num [jet]
    positivity
  have := h x hx
  unfold jet at this
  linarith only [this]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact
