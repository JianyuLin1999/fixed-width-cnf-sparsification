import BoxScales

/-!
# Feasible side lengths, table size, and site alphabet at all large log budgets
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
open Real


structure Trade (k : ℕ) (t : State) (η c P : ℝ) : Prop where
  eta : 0 < η
  slack : 2*η < t.θ
  pos : 0 < c
  one : c ≤ 1
  trade : c * billK k t ≤ η / 2
  price : t.rate * (t.θ+η) < (t.θ-2*η)*P

theorem small_site {t : State} (hk : 1 ≤ k) (ha : 0 < a) :
    ∀ᶠ L : ℝ in atTop, ∀ s m : ℕ, 1 ≤ s → (s:ℝ)^k ≤ y*L →
    t.rate*y/(a/2) ≤ s → exp (a*L) ≤ (m:ℝ) → (m:ℝ) ≤ exp (2*a*L) →
    light k s m t ∧ ((s:ℝ)*m ≤ exp (3*a*L)) := by
  filter_upwards [dominate 1 (show 0 < a/2 by positivity) y,
    eventually_gt_atTop (0:ℝ)] with L hh hl
  rw [pow_one,zero_mul,exp_zero,mul_one] at hh
  intro s m hs hs' ht hm hm'
  have hsp : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hu := (pow_one (s:ℝ)).symm.le.trans
    ((pow_le_pow_right₀ hsp hk).trans (hs'.trans hh))
  have hb := subpower hk hl hs (by positivity : 0 < a/2) hs' t.lpos.le ht
  constructor
  · unfold light
    have hm0 := (exp_pos _).trans_le hm
    rw [←div_eq_inv_mul,←mul_div_assoc,div_le_iff₀ hm0,one_mul]
    apply le_trans (mul_le_mul hu (exp_le_exp.mpr hb) (exp_pos _).le (exp_pos _).le)
    rw [←exp_add,show a/2*L + a/2*L = a*L by ring]
    exact hm
  apply le_trans (mul_le_mul hu hm' (by positivity) (exp_pos _).le)
  rw [←exp_add,exp_le_exp]
  nlinarith

theorem fit_tables {t : State} {P α : ℝ} (hc : Trade k t η c P)
    (hL : 0 < L) (hs : 1 ≤ s) (hd : 1 ≤ η^3 * (s:ℝ)^k)
    (hm : 0 < m) (hml : light k s m t) (hmu : (m:ℝ) ≤ exp (2*a*L))
    (hb : exp (α*L) ≤ (b:ℝ)) (he : k*(2*a) ≤ α)
    (hy : (s:ℝ)^k ≤ y*L) (hx : (k:ℝ)*(2*a) + t.rate*(t.θ+η)*y ≤ k*α) :
    Feasible k s b m t η c := by
  have hmp := pow_le_pow_left₀ (by positivity) hmu k
  rw [←exp_nat_mul] at hmp
  refine ⟨hs,hm,?_,hml,hd,?_,hc.eta,hc.slack,hc.pos,hc.one,hc.trade⟩
  · have hh : (m:ℝ)^k ≤ b := by
      refine hmp.trans ((exp_le_exp.mpr ?_).trans hb)
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right he hL.le
    exact_mod_cast hh
  apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le hb k)
  apply le_trans (mul_le_mul_of_nonneg_right hmp (exp_pos _).le)
  rw [←exp_add,←exp_nat_mul,exp_le_exp]
  have ht := mul_le_mul_of_nonneg_left hy
    (mul_nonneg t.lpos.le (add_nonneg t.θ_pos.le hc.eta.le))
  linarith [mul_le_mul_of_nonneg_right hx hL.le]


end
end Typical.Boxes
