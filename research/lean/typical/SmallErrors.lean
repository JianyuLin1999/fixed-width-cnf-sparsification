import ShapeWhp

/-!
# Necessity on the entire decreasing-error scale

The two one-sided conditions handle zero error without assigning a
value to the logarithm of zero. They also allow oscillations beyond
the endpoint and separately state what each direction needs.
-/
namespace Typical.Profile
open Finset Extensions Moments Packing Signal Induced Trim Filter
open scoped Classical Topology
noncomputable section
variable {k n : ℕ} {A α b γ ε : ℝ} {err : ℕ → ℝ} {M : ℕ → ℕ}

def gap (k : ℕ) (b : ℝ) := shape k 1 - shape k b

def AtMost (k : ℕ) (b : ℝ) (err : ℕ → ℝ) : Prop :=
  ∀ c, c < gap k b → ∀ᶠ n in atTop, err n ≤ sizeExp k (-c) n

def AtLeast (k : ℕ) (b : ℝ) (err : ℕ → ℝ) : Prop :=
  ∀ c, gap k b < c → ∀ᶠ n in atTop, sizeExp k (-c) n ≤ err n

theorem overhead (hk : 2 ≤ k) (he : 0 < ε) (A : ℝ) :
    ∀ᶠ n in atTop, ((n.choose k:ℝ)+1)*Real.exp (A*scale k n) ≤ sizeExp k ε n := by
  have hp : 0 < ε/2 := by positivity
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [((scale_top hk).const_mul_atTop hp).eventually_ge_atTop ((k:ℝ)+1),
    (ht.const_mul_atTop hp).eventually_ge_atTop A,
    (scale_top hk).eventually_ge_atTop 0,eventually_ge_atTop 2] with n h₁ h₂ hr hn
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0:ℝ) < n := by linarith
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hh : (n.choose k:ℝ)+1 ≤ (n:ℝ)^(k+1) := by
    have h : (n.choose k:ℝ) ≤ (n:ℝ)^k := by exact_mod_cast Nat.choose_le_pow n k
    rw [pow_succ]
    have hu := one_le_pow₀ (show 1 ≤ (n:ℝ) by linarith) (n:=k)
    linarith [mul_le_mul_of_nonneg_left hn' (by positivity : 0 ≤ (n:ℝ)^k)]
  apply (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans
  rw [show (n:ℝ)^(k+1) = Real.exp (↑(k+1:ℕ)*Real.log n) by
    rw [Real.exp_nat_mul,Real.exp_log hnp],← Real.exp_add,sizeExp,Real.exp_le_exp,
    Nat.cast_add,Nat.cast_one,speed]
  change A ≤ ε/2*Real.log n at h₂
  linarith only [mul_le_mul_of_nonneg_right h₁ hl,mul_le_mul_of_nonneg_right h₂ hr]

theorem tiny_layer (hk : 2 ≤ k) (hg : 1 < γ) (hgb : γ < b)
    (hs : AtMost k b err) (A : ℝ) : Tiny k γ A err := by
  have h := decreasing hk hg hgb
  let v := (shape k γ-shape k b)/4
  have hv : 0 < v := by unfold v; linarith
  let c := gap k b-v
  have hc : c < gap k b := sub_lt_self _ hv
  apply (solutions_upper hk hv).mono
  filter_upwards [hs c hc,anchor_shape hk (show 0 < γ by linarith) hv,overhead hk hv A]
    with n herr hj ho H hH
  rw [le_div_iff₀ (by positivity),threshold,price,Real.exp_neg,inv_mul_eq_div,
    le_div_iff₀ (by positivity),mul_assoc]
  apply le_trans _ hj
  have hp : 0 < sizeExp k (-c) n := Real.exp_pos _
  have hp' : 0 < sizeExp k (shape k 1+v) n := Real.exp_pos _
  apply (mul_le_mul (mul_le_mul herr hH (by positivity) hp.le) ho (by positivity)
    (mul_pos hp hp').le).trans_eq
  unfold sizeExp
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  unfold c v gap
  ring

theorem lower_profile (hk : 2 ≤ k) (ha : 0 ≤ α) (hroom : 3 ≤ k ∨ α < Real.log 2)
    (hb : 1 < b) (hb' : b ≤ boundary k) (hs : AtMost k b err)
    (rate : Tendsto (fun n : ℕ => Real.log (M n) / scale k n) atTop (𝓝 α)) :
    Lower k M err (cost k α b) :=
  from_layers hk ha hroom hb hb' (fun _ hg hg' A _ => tiny_layer hk hg hg' hs A) rate

end
end Typical.Profile
