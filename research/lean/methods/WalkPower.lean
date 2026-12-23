import WalkPoint

/-!
# Keeping a constant fraction of the probability on the largest block
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real
namespace Gates

theorem segment (ht : 0 ≤ t) (ht' : t ≤ 1) (a : ℝ) :
    t * (1-exp (-a)) ≤ 1-exp (-(t*a)) := by
  have h : 1 ≤ (1-t)*exp (t*a) + t*exp (t*a-a) := by
    have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t*a)) (sub_nonneg.mpr ht')
    have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t*a-a)) ht
    linarith only [h₁,h₂]
  have hh := mul_le_mul_of_nonneg_right h (exp_pos (-(t*a))).le
  rw [add_mul,mul_assoc,mul_assoc t,←exp_add,←exp_add,add_neg_cancel,
    show t*a-a+-(t*a) = -a by ring,exp_zero] at hh
  linarith

theorem at_label (hm : 0 < m) (hk : 0 < k)
    (ha : a ≤ k*(n*zero m)) (hx : x ≤ 1-exp (-a)) (u : Fin k) :
    ((u.val:ℝ)+1) * (x/k) ≤ 1-survival m ((u.val+1)*n) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let v : ℝ := (u.val:ℝ)+1
  have hv : 0 < v := by unfold v;positivity
  have hf : v/k ≤ 1 := (div_le_one hk').mpr (by unfold v;exact_mod_cast u.isLt)
  calc
    _ = (v/k)*x := by unfold v;ring
    _ ≤ (v/k)*(1-exp (-a)) := mul_le_mul_of_nonneg_left hx (by positivity)
    _ ≤ 1-exp (-(v/k*a)) := segment (by positivity) hf a
    _ ≤ _ := by
      refine sub_le_sub_left ?_ _
      have ht : v/k*a ≤ ↑((u.val+1)*n)*zero m := by
        refine (mul_le_mul_of_nonneg_left ha (div_nonneg hv.le hk'.le)).trans_eq ?_
        rw [←mul_assoc,div_mul_cancel₀ _ hk'.ne']
        push_cast
        unfold v
        ring
      refine le_trans ?_ (Real.exp_le_exp.mpr (neg_le_neg ht))
      rw [←mul_neg,exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith [zero_le hm])
        (by linarith only [add_one_le_exp (-zero m)]) _

end Gates

end
end Flagship.Containers.Routing.Half.Walk
