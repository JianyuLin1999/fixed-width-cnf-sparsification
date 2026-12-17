import BarrierAux

/-!
# Cost of the auxiliary block at the first exposure
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}

theorem auxiliary_cost (hz : 1 ≤ z) (hp : 0 < p) (hu : p ≤ 1) (hs : 4*a ≤ p)
    (hk : 1 ≤ k) (s : ℕ) :
    Real.exp (countAux k s p z * a) ≤ 8^k * z^(k-1-s) := by
  have ht : (1:ℝ) ≤ target k s z :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hz)
  have hh := Real.log_nonneg ht
  have h₁ := Nat.ceil_lt_add_one (div_nonneg hh (by linarith : (0:ℝ) ≤ p/2))
  change (countAux k s p z:ℝ) < _ at h₁
  have h₂ : countAux k s p z * (p/2) < Real.log (target k s z) + p/2 := by
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_right h₁ (by linarith : (0:ℝ) < p/2))
    rw [add_mul,one_mul,div_mul_cancel₀ _ (by linarith)]
  have h₃ : countAux k s p z * a + countAux k s p z * a ≤
      Real.log (target k s z) + 1 := by
    linarith [mul_le_mul_of_nonneg_left hs
      (Nat.cast_nonneg (α:=ℝ) (countAux k s p z))]
  apply (mul_self_le_mul_self_iff (by positivity) (by positivity)).mpr
  rw [←Real.exp_add]
  apply (Real.exp_le_exp.mpr h₃).trans
  rw [Real.exp_add,Real.exp_log (by linarith : 0 < target k s z),target]
  have h₄ : Real.exp 1 ≤ (3:ℝ)^k := by
    apply le_trans (show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9])
    exact le_self_pow₀ (by norm_num) (by omega)
  apply (mul_le_mul_of_nonneg_left h₄ (by positivity :
    (0:ℝ) ≤ (12:ℝ)^k * z^(2*(k-1-s)))).trans
  calc
    _ = (12*3:ℝ)^k * z^(2*(k-1-s)) := by rw [mul_pow];ring
    _ ≤ (8*8:ℝ)^k * z^(2*(k-1-s)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
    _ = _ := by rw [mul_pow,two_mul (k-1-s),pow_add];ring

omit [DecidableEq V] in
theorem scale (g : Params W D k s p t) (ha : 0 < a) (hs : 4*a ≤ p)
    (hz : 4 ≤ z) (hn : a*W.card = z^2*k) (hd : D.card = countAux k s p z) :
    Scale W D k s p t a z := by
  refine ⟨g,ha,hs,by linarith,hn,?_,?_,?_⟩
  · rw [hd];exact auxiliary_size hz ha hs hn s
  · rw [hd];exact auxiliary_min (by linarith) g.hp k s
  · rw [hd];exact auxiliary_cost (by linarith) g.hp g.unit hs (by have := g.step;omega) s

end
end Flagship.Containers.Routing.RatioBound.Barrier
