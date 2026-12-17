import BudgetPrice

/-!
# Transferring any typical dictionary obstruction to projected clauses
-/
namespace Typical.Budget
open Filter Flagship.Grouping
open scoped Topology
noncomputable section
variable {k w : ℕ} {a M p : ℕ → ℕ} {err : ℕ → ℝ} {ε δ d : ℝ}

def fails (k w : ℕ) (M : ℕ → ℕ) (err : ℕ → ℝ) (a p : ℕ → ℕ) : Prop :=
  Tendsto (fun n => prob (event n k w (a n) (p n) (M n) (err n))) atTop (𝓝 0)

theorem with_fee (h : Profile.Lower k M err d) (hk : 1 ≤ k) (hw : k ≤ w)
    (he : 0 < ε) (hd : 0 < δ) (hd' : δ ≤ 1) (hs : δ*slack k ≤ ε*Real.log 2)
    (hp : ∀ᶠ n in atTop, p n ≤ n^k)
    (hb : ∀ᶠ n in atTop, (p n:ℝ)*(fee w δ+charge n k w (a n)) ≤
      (d-2*ε)*n.choose k*Real.log 2) :
    fails k w M err a p := by
  apply h ε he (fun n => catalogue n (a n) w (p n))
  filter_upwards [choose_size hk,hp,hb,eventually_ge_atTop 1] with n hn hp' hb' hn'
  apply (count hn' hk hw hp' hd hd' (a n)).trans
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hn hd.le,
    mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) (n.choose k)),hb']

theorem choose_fee (k : ℕ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ*slack k ≤ ε*Real.log 2 := by
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hs := slack_pos k
  exact ⟨min 1 (ε*Real.log 2/slack k),by positivity,min_le_left _ _,
    (le_div_iff₀ hs).mp (min_le_right _ _)⟩

theorem negligible_fee (h : Profile.Lower k M err d) (hk : 1 ≤ k) (hw : k ≤ w)
    (he : 0 < ε) (hp : Tendsto (fun n => (p n:ℝ)/n.choose k) atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, (p n:ℝ)*charge n k w (a n) ≤
      (d-ε)*n.choose k*Real.log 2) :
    fails k w M err a p := by
  have he' : 0 < ε/4 := by positivity
  obtain ⟨δ,hd,hd',hs⟩ := choose_fee k he'
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  apply with_fee h hk hw he' hd hd' hs
  · filter_upwards [hp.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop k] with n ht hn
    have hv := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.choose_pos hn)
    have h₁ := (div_lt_one hv).mp ht
    exact (Nat.cast_lt.mp h₁).le.trans (Nat.choose_le_pow _ _)
  have h₁ : Tendsto (fun n => (p n:ℝ)/n.choose k * fee w δ) atTop (𝓝 0) := by
    simpa only [zero_mul] using hp.mul_const (fee w δ)
  filter_upwards [h₁.eventually (gt_mem_nhds (by positivity : 0 < ε/2*Real.log 2)),
    eventually_ge_atTop k,hb] with n ht hn hb'
  have hv := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.choose_pos hn)
  rw [div_mul_eq_mul_div] at ht
  linarith only [(div_lt_iff₀ hv).mp ht,hb']

theorem diverging (h : Profile.Lower k M err d) (hk : 1 ≤ k) (hw : k ≤ w)
    (he : 0 < ε) (hg : Tendsto (fun n => charge n k w (a n)) atTop atTop)
    (hb : ∀ᶠ n in atTop, (p n:ℝ)*charge n k w (a n) ≤
      (d-ε)*n.choose k*Real.log 2) :
    fails k w M err a p := by
  apply negligible_fee h hk hw he _ hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ => (0:ℝ)) tendsto_const_nhds
    (tendsto_const_nhds.div_atTop hg (a:=(d-ε)*Real.log 2)) (Eventually.of_forall (fun _ => by positivity)) ?_
  filter_upwards [hg.eventually (eventually_gt_atTop 0),eventually_ge_atTop k,hb] with n ht hn hb'
  have hv := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.choose_pos hn)
  apply (div_le_div_iff₀ hv ht).mpr
  linarith only [hb']

end
end Typical.Budget
