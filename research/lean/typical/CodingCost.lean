import Projected
import Induced

/-!
# The leading coefficient in the description length of projected CNFs

The alphabet bound holds even for an unlimited number of witnesses.
We count unordered sets of clauses by tilting at V^{1-w}. This cancels
a full log V per clause and requires no lower bound on the clause count.
-/
open Finset Filter
open Flagship.Projected
namespace Typical.Coding
noncomputable section
variable {w p k n V : ℕ}

theorem alphabet (N w : ℕ) (hN : 1 ≤ N) :
    B N w ≤ (w+1) * N^w := by
  unfold B
  calc
    _ ≤ ∑ _i ∈ range (w+1), N^w := by
      refine sum_le_sum fun i hi => (Nat.choose_le_pow _ _).trans ?_
      exact Nat.pow_le_pow_right hN (by have := mem_range.mp hi; omega)
    _ = _ := by simp

theorem cost {N : ℕ} (hp : p ≤ N) (hn : 1 ≤ N) (hnv : N ≤ V) (hw : 1 ≤ w) :
    (B (B N w) p : ℝ) ≤ Real.exp (((w:ℝ)+1)*N + p * ((w-1:ℕ):ℝ) * Real.log V) := by
  let L := B N w
  let T : ℝ := (V:ℝ)^(w-1)
  have hv : (1:ℝ) ≤ V := by exact_mod_cast hn.trans hnv
  have hvp : (0:ℝ) < V := by linarith
  have ht : 1 ≤ T := one_le_pow₀ hv
  have ht' : 0 < T := by linarith
  have hl : p ≤ L := by
    apply hp.trans
    have h := single_le_sum (f:=fun i => N.choose i) (fun i _ => Nat.zero_le _)
      (show 1 ∈ range (w+1) by simp; omega)
    simpa [L,B] using h
  have hc : (L:ℝ) ≤ ((w:ℝ)+1)*N*T := by
    unfold T
    have hu : L ≤ (w+1)*N*V^(w-1) := by
      apply (alphabet N w hn).trans
      calc
        _ = (w+1)*N*N^(w-1) := by rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hw]
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnv _)
    exact_mod_cast hu
  have h0 := volume_weighted hl (inv_nonneg.mpr ht'.le) (inv_le_one_of_one_le₀ ht)
  rw [inv_pow, ← div_eq_mul_inv] at h0
  apply (div_le_div_iff_of_pos_right (show 0 < T^p by positivity)).mp
  rw [Real.exp_add, mul_assoc (p:ℝ), Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log hvp]
  change (volume L p : ℝ) / T^p ≤ Real.exp (((w:ℝ)+1)*N) * T^p / T^p
  rw [mul_div_cancel_right₀ _ (by positivity)]
  refine h0.trans ((pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) L).trans ?_)
  rw [← Real.exp_nat_mul, Real.exp_le_exp, ← div_eq_mul_inv]
  exact (div_le_iff₀ ht').mpr hc

end
end Typical.Coding

namespace Typical.Coding
variable {k w : ℕ} {ε d : ℝ}

/-- A saving in the normalized number of clauses yields a saving
in the number of dictionary bits, uniformly over all witness counts. -/
theorem eventual_cost (hk : 2 ≤ k) (hw : 2 ≤ w) (he : 0 < ε)
    (p : ℕ → ℕ)
    (hb : ∀ᶠ n : ℕ in atTop,
      (p n:ℝ) * ((w-1:ℕ):ℝ) * Real.log (n.choose k) ≤
        (d-2*ε) * n.choose k * Real.log 2) :
    ∀ᶠ n : ℕ in atTop,
      (B (B ((n+(p n-1))*2) w) (p n) : ℝ) ≤
        (2:ℝ)^((d-ε) * n.choose k) := by
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  let a : ℝ := min (1/4) (ε * Real.log 2 / (4*((w:ℝ)+1)))
  have ha : 0 < a := by unfold a; positivity
  have ha' : 4*a ≤ 1 := by have hh : a ≤ 1/4 := min_le_left _ _; linarith
  have ha'' : a * (4*((w:ℝ)+1)) ≤ ε * Real.log 2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have htop := Real.tendsto_log_atTop.comp (choose_tendsto (show 0 < k by omega))
  filter_upwards [hb, Induced.metadata_small hk ha, eventually_ge_atTop 1,
    htop.eventually (eventually_ge_atTop (max (d * Real.log 2 / a) 1))] with n hb' hn hn' hv
  let V := n.choose k
  let N := (n+(p n-1))*2
  change max (d * Real.log 2 / a) 1 ≤ Real.log V at hv
  change (n:ℝ) ≤ a*V at hn
  have hlog : 0 < Real.log V := lt_of_lt_of_le zero_lt_one (le_max_right _ _ |>.trans hv)
  have h₁ : (1:ℝ) ≤ ((w-1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ w-1 by omega)
  have hp : (p n:ℝ) ≤ a*V := by
    apply le_of_mul_le_mul_right _ hlog
    calc
      _ ≤ (p n:ℝ) * ((w-1:ℕ):ℝ) * Real.log V :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h₁) hlog.le
      _ ≤ _ := hb'
      _ ≤ (d * Real.log 2) * V := by
        change (d-2*ε) * (V:ℝ) * Real.log 2 ≤ _
        nlinarith [show 0 ≤ ε*(V:ℝ)*Real.log 2 by positivity]
      _ ≤ (Real.log V * a) * V := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ ha).mp ((le_max_left _ _).trans hv)) (by positivity)
      _ = _ := by ring
  have hN : (N:ℝ) ≤ (4*a) * V := by
    have h : (N:ℝ) ≤ ((n:ℝ)+p n)*2 := by exact_mod_cast (show N ≤ (n+p n)*2 by unfold N; omega)
    linarith
  have hNV : N ≤ V := by
    exact_mod_cast hN.trans (mul_le_of_le_one_left (by positivity) ha')
  have hN' : ((w:ℝ)+1)*N ≤ ε * Real.log 2 * V := by
    apply (mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ (w:ℝ)+1)).trans
    nlinarith [mul_le_mul_of_nonneg_right ha'' (by positivity : 0 ≤ (V:ℝ))]
  refine (cost (show p n ≤ N by unfold N; omega)
    (show 1 ≤ N by unfold N; omega) hNV (by omega : 1 ≤ w)).trans ?_
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),Real.exp_le_exp]
  change ((w:ℝ)+1)*N + (p n:ℝ) * ((w-1:ℕ):ℝ) * Real.log V ≤
    Real.log 2 * ((d-ε) * V)
  change (p n:ℝ) * ((w-1:ℕ):ℝ) * Real.log V ≤ (d-2*ε) * V * Real.log 2 at hb'
  linarith

end Typical.Coding
