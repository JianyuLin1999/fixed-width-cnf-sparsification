import Balance

/-!
# The only remaining random graph input to the probe argument

The small-layer density test is independent of the dictionary, of the
probe count and of the region decoder.
-/
namespace Typical.Signal
open Filter Finset Induced Face
open scoped Classical Topology
noncomputable section
variable {k p m : ℕ} {A C ε α z d θ δ : ℝ} {M : ℕ → ℕ}

def Transfers (k p : ℕ) (A C ε : ℝ) :=
  WHP k fun n H => ∀ D ⊆ H, price A (scale k n) * (solutions (edges n k) H).card ≤
    2 * ((close (edges n k) D (limit A ε (scale k n)) (solutions (edges n k) H)).card : ℝ) →
    thick p C D

theorem recovery (hk : 2 ≤ k) (hm : 0 < m)
    (ht : 0 < θ) (htz : θ ≤ z/2) (cut : Cut k m C (max 0 (d-ε/4)) z θ)
    (transfer : Transfers k (k*m) A C ε) :
    Reads k A ε d z (fun _ => region (tint z) θ) := by
  apply WHP.mono (WHP.and transfer (balanced (by omega) ⌊1/θ⌋₊ ht))
  filter_upwards [eventually_ge_atTop k] with n hn H h D hd hc
  exact decode hk hn hm ht htz cut h.2 hd (h.1 D hd hc)

theorem choose_slack (k : ℕ) (α : ℝ) (he : 0 < ε) :
    ∃ A C : ℝ, α < A ∧ A < C ∧ max 0 (Real.exp (-(k:ℝ)*α)-ε/4) < Real.exp (-(k:ℝ)*C) := by
  have hc : Continuous (fun x : ℝ => Real.exp (-(k:ℝ)*x)) := by fun_prop
  have h : ∀ᶠ C in 𝓝[>] α, Real.exp (-(k:ℝ)*α)-ε/4 < Real.exp (-(k:ℝ)*C) :=
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt
      (by linarith)
  have hp : ∀ᶠ C in 𝓝[>] α, α < C := self_mem_nhdsWithin
  obtain ⟨C,hC,hb⟩ := (hp.and h).exists
  obtain ⟨A,hA,hAC⟩ := exists_between hC
  exact ⟨A,C,hA,hAC,max_lt (Real.exp_pos _) hb⟩

theorem via_transfer (hk : 2 ≤ k) (hα : 0 ≤ α)
    (hd : 0 ≤ δ) (hd' : δ < 1) (he : 0 < ε)
    (transfer : ∀ (p : ℕ), k ≤ p → ∀ A C, 0 < A → A < C → Transfers k p A C ε)
    (rate : Tendsto (fun n : ℕ => Real.log (M n) / scale k n) atTop (𝓝 α))
    (D : ∀ n, Dictionary n)
    (budget : ∀ᶠ n : ℕ in atTop, ((D n).card : ℝ) ≤
      (2 : ℝ)^((Real.exp (-(k : ℝ)*α)-ε) * n.choose k)) :
    Tendsto (fun n => prob (successes (edges n k) (D n) (M n) δ)) atTop (𝓝 0) := by
  obtain ⟨A,C,hA,hC,hc⟩ := choose_slack k α he
  obtain ⟨z,hz,hz',hh⟩ := choose_tolerance he
  obtain ⟨m,hm,θ,ht,htz,hcut⟩ := choose_cut hk hz (le_max_left _ _) hc
  exact reduced hk hα hA hd hd' he hz hz' hh
    (recovery hk hm ht htz hcut
      (transfer _ (Nat.le_mul_of_pos_right k hm) _ _ (hα.trans_lt hA) hC))
    rate D budget

end
end Typical.Signal
