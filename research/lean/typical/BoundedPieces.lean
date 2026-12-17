import MatchedOrder

/-!
# A fixed exponential envelope on the number of pieces suffices
-/
namespace Typical.Budget
open Filter Finset Signal Induced
open scoped Topology Classical
noncomputable section
variable {k : ℕ} {M M' : ℕ → ℕ} {err : ℕ → ℝ} {α δ d : ℝ}

def envelope (k : ℕ) (α : ℝ) (n : ℕ) := ⌈Real.exp (α*scale k n)⌉₊

theorem envelope_limit (hk : 2 ≤ k) (hα : 0 ≤ α) :
    Tendsto (fun n : ℕ => Real.log (envelope k α n)/scale k n) atTop (𝓝 α) := by
  have h₁ : Tendsto (fun n => α + Real.log 2 / scale k n) atTop (𝓝 α) := by
    simpa using (tendsto_const_nhds (x:=α)).add
      (tendsto_const_nhds (x:=Real.log 2) |>.div_atTop (scale_top hk))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁ ?_ ?_
  · filter_upwards [(scale_top hk).eventually (eventually_gt_atTop 0)] with n hn
    apply (le_div_iff₀ hn).mpr
    exact (Real.log_exp _).symm.le.trans (Real.log_le_log (Real.exp_pos _) (Nat.le_ceil _))
  filter_upwards [(scale_top hk).eventually (eventually_gt_atTop 0)] with n hn
  have h₀ := Real.one_le_exp (mul_nonneg hα hn.le)
  have he : 0 < (envelope k α n:ℝ) := (Real.exp_pos _).trans_le (Nat.le_ceil _)
  have hu : (envelope k α n:ℝ) ≤ Real.exp (α*scale k n)*2 := by
    unfold envelope
    linarith only [Nat.ceil_lt_add_one (Real.exp_pos (α*scale k n)).le,h₀]
  apply (div_le_iff₀ hn).mpr
  rw [add_mul,div_mul_cancel₀ _ hn.ne']
  have h₂ := Real.log_le_log he hu
  rwa [Real.log_mul (Real.exp_pos _).ne' (by norm_num),Real.log_exp] at h₂

theorem fewer (h : Profile.Lower k M' err d) (hm : ∀ᶠ n in atTop, M n ≤ M' n) :
    Profile.Lower k M err d := by
  intro ε he D hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h ε he D hb)
    (Eventually.of_forall (fun _ => prob_nonneg _)) ?_
  filter_upwards [hm] with n hn
  apply prob_mono
  intro H hH
  obtain ⟨ht,C,hc,hs,hh⟩ := mem_filter.mp hH
  exact mem_filter.mpr ⟨ht,C,hc,hs.trans hn,hh⟩

theorem positive (hk : 2 ≤ k) (hα : 0 ≤ α)
    (hm : ∀ᶠ n in atTop, (M n:ℝ) ≤ Real.exp (α*scale k n))
    (hd : 0 ≤ δ) (hd' : δ < 1) (herr : ∀ᶠ n in atTop, err n ≤ δ) :
    Profile.Lower k M err (Real.exp (-(k:ℝ)*α)) := by
  apply fewer (M':=envelope k α)
  · exact fun _ he D => lower_variable hk hα hd hd' he (envelope_limit hk hα) D err herr
  exact hm.mono fun _ hn => Nat.cast_le.mp (hn.trans (Nat.le_ceil _))

theorem dense_law (hk : 2 ≤ k) (hα : 0 ≤ α)
    (hm : ∀ᶠ n in atTop, (M n:ℝ) ≤ Real.exp (α*scale k n))
    (hd : 0 ≤ δ) (hd' : δ < 1) (herr : ∀ᶠ n in atTop, err n ≤ δ) :
    Matched k M err :=
  matched hk (Real.exp_pos _) (positive hk hα hm hd hd' herr)

end
end Typical.Budget
