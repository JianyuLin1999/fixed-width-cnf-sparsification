import BoxChain

/-!
# Separating exponential and subordinate parameters without hidden rate assumptions
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
open Real


theorem dominate (n : ℕ) (h : x < y) (c : ℝ) :
    ∀ᶠ L : ℝ in atTop, c*L^n*exp (x*L) ≤ exp (y*L) := by
  have hd := sub_pos.mpr h
  have ht := (tendsto_exp_div_pow_atTop n).comp (tendsto_id.const_mul_atTop hd)
  filter_upwards [ht.eventually (eventually_ge_atTop (c/(y-x)^n)),
    eventually_gt_atTop (0:ℝ)] with L hh hl
  change c/(y-x)^n ≤ exp ((y-x)*L) / ((y-x)*L)^n at hh
  rw [mul_pow,←div_div] at hh
  have hz : c * L^n ≤ exp ((y-x)*L) := by
    rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div _ _ (L^n)] at hh
    exact (div_le_div_iff_of_pos_right (by positivity)).mp hh
  rw [sub_mul,exp_sub,le_div_iff₀ (exp_pos _)] at hz
  exact hz

theorem scale_nat (hx : 0 < x) (hy : x < y) :
    ∀ᶠ L : ℝ in atTop, ∃ n : ℕ, 0 < n ∧ exp (x*L) ≤ (n:ℝ) ∧ (n:ℝ) ≤ exp (y*L) := by
  filter_upwards [dominate 0 hy 2,eventually_gt_atTop (0:ℝ)] with L hh hl
  simp only [pow_zero,mul_one] at hh
  have h := exp_pos (x*L)
  refine ⟨⌈exp (x*L)⌉₊,Nat.ceil_pos.mpr h,Nat.le_ceil _,?_⟩
  have := Nat.ceil_lt_add_one h.le
  linarith [one_le_exp (mul_nonneg hx.le hl.le)]

theorem scale_root (hk : 1 ≤ k) (hx : 0 < x) (hy : x < y) (c : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∃ s : ℕ, 1 ≤ s ∧ c ≤ s ∧ x*L ≤ (s:ℝ)^k ∧ (s:ℝ)^k ≤ y*L := by
  let g := fun L => (y*L) ^ (k:ℝ)⁻¹
  have hp := hx.trans hy
  have ht : Tendsto g atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp (tendsto_id.const_mul_atTop hp)
  have h := (tendsto_nat_floor_div_atTop.comp ht).pow k
  rw [one_pow] at h
  filter_upwards [h.eventually (lt_mem_nhds ((div_lt_one hp).mpr hy)),
    ht.eventually (eventually_gt_atTop 1),ht.eventually (eventually_ge_atTop (c+1)),
    eventually_gt_atTop (0:ℝ)] with L hf h1 hc hl
  have he : g L ^ k = y*L := rpow_inv_natCast_pow (by positivity) (by omega)
  change x/y < ((⌊g L⌋₊:ℝ)/g L)^k at hf
  rw [div_pow,he] at hf
  refine ⟨⌊g L⌋₊,Nat.floor_pos.mpr h1.le,by linarith [Nat.lt_floor_add_one (g L)],?_,?_⟩
  · rw [div_lt_div_iff₀ hp (by positivity)] at hf
    apply le_of_mul_le_mul_left _ hp
    nlinarith
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by linarith)) k).trans_eq he

theorem subpower (hk : 1 ≤ k) (hL : 0 < L) (hs : 1 ≤ s) (ha : 0 < a)
    (h : (s:ℝ)^k ≤ y*L) (hc : 0 ≤ c) (ht : c*y/a ≤ s) :
    c*(s:ℝ)^(k-1) ≤ a*L := by
  rw [div_le_iff₀ ha] at ht
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < s by exact_mod_cast hs)
  rw [mul_assoc,←pow_succ,Nat.sub_add_cancel hk]
  nlinarith [mul_le_mul_of_nonneg_left h hc,mul_le_mul_of_nonneg_right ht hL.le]

end
end Typical.Boxes
