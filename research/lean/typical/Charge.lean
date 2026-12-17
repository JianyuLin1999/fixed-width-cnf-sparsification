import LinkStep

/-!
# Solving the graph recurrence

The integer counts exceptional vertex choices, and a fractional
remainder is paid by masks. The neighborhood estimate only needs
a strict inequality at each of the finitely many levels.
-/
namespace Typical.Links
open Finset Extensions Signal Induced Trials Blocks Packing Profile Filter Moments
open scoped Classical Topology
noncomputable section
variable {m i : ℕ} {x d a b γ : ℝ}

def charge (m : ℕ) (a b : ℝ) : ℝ :=
  m*Real.log 2 + (a-m*Real.log 2)/b

def coefficient (m : ℕ) (a b : ℝ) := Real.exp (-(charge m a b)*2)

theorem right_slack {f : ℝ → ℝ} (hf : Continuous f) (h : d < f x) :
    ∃ y, x < y ∧ d < f y := by
  have h₁ : ∀ᶠ y in 𝓝[>] x, x < y := self_mem_nhdsWithin
  exact (h₁.and ((hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt h)).exists

theorem charge_ge (m : ℕ) (a : ℝ) (hg : 1 ≤ γ) : a/γ ≤ charge m a γ := by
  have hp : 0 < γ := by linarith
  rw [charge]
  field_simp
  linarith [mul_le_mul_of_nonneg_left hg (mul_nonneg (Nat.cast_nonneg m) log2_pos.le)]

theorem charge_shift (m : ℕ) (a γ : ℝ) :
    charge (m+1) a γ = charge m (a-Real.log 2) γ + Real.log 2 := by
  unfold charge
  push_cast
  ring

theorem coefficient_shift (m : ℕ) (a γ : ℝ) :
    4*coefficient (m+1) a γ = coefficient m (a-Real.log 2) γ := by
  unfold coefficient
  rw [charge_shift,show -(charge m (a-Real.log 2) γ + Real.log 2)*2 =
    -(charge m (a-Real.log 2) γ)*2 - (Real.log 2+Real.log 2) by ring,
    Real.exp_sub,Real.exp_add,Real.exp_log (by norm_num)]
  ring

theorem charge_pay (m : ℕ) (hg : 1 < γ) (ha : 0 ≤ a) (hd : d < coefficient m a γ) :
    ∃ C, 0 < C ∧ a < C*γ ∧ d < Real.exp (-C*2) := by
  obtain ⟨C,hC,hc⟩ := right_slack (x:=charge m a γ) (f:=fun C => Real.exp (-C*2)) (by fun_prop) hd
  have hp : 0 < γ := by linarith
  have hh := (charge_ge m a hg.le).trans_lt hC
  exact ⟨C,(div_nonneg ha hp.le).trans_lt hh,(div_lt_iff₀ hp).mp hh,hc⟩

theorem down (ha : a < ((m+1+1:ℕ):ℝ)*Real.log 2)
    (hd : d < coefficient (m+1) a γ) :
    ∃ b, a-Real.log 2 < b ∧ b < ((m+1:ℕ):ℝ)*Real.log 2 ∧ 4*d < coefficient m b γ := by
  let x := a-Real.log 2
  have hh : 4*d < coefficient m x γ := by
    unfold x
    rw [← coefficient_shift]
    linarith
  have hx : x < ((m+1:ℕ):ℝ)*Real.log 2 := by unfold x; push_cast at ha ⊢; linarith
  have h₀ : Continuous (fun u => coefficient m u γ) := by unfold coefficient charge; fun_prop
  have h₁ : ∀ᶠ u in 𝓝[>] x, x < u := self_mem_nhdsWithin
  exact (h₁.and (((eventually_lt_nhds hx).filter_mono nhdsWithin_le_nhds).and
    ((h₀.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt hh))).exists

theorem link_bound (hg : 1 < γ) (hg' : γ < 2) (i : ℕ)
    (ha : a < ((m+1:ℕ):ℝ)*Real.log 2)
    (hd : 0 < d) (hd' : d < coefficient m a γ) :
    Bounds i γ a d := by
  induction m generalizing i a d with
  | zero =>
    by_cases hn : a < 0
    · exact base i hg hg' hn d
    obtain ⟨C,hC,hc,hde⟩ := charge_pay 0 hg (le_of_not_gt hn) hd'
    have hh : a-Real.log 2 < 0 := by norm_num at ha; linarith
    obtain ⟨b,hb,hb'⟩ := exists_between hh
    exact induction_step hg hg' hC hc hb hd hde le_rfl
      (base (i+1) hg hg' hb' _) (base (i+2) hg hg' hb' _)
  | succ m ih =>
    by_cases hn : a < 0
    · exact base i hg hg' hn d
    obtain ⟨C,hC,hc,hde⟩ := charge_pay (m+1) hg (le_of_not_gt hn) hd'
    obtain ⟨b,hb,hb',he⟩ := down ha hd'
    have hp : 0 < 4*d := by positivity
    exact induction_step hg hg' hC hc hb hd hde le_rfl
      (ih (i+1) hb' hp he) (ih (i+2) hb' hp he)

end
end Typical.Links
