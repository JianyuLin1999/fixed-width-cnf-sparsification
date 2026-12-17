import UpperProfile

/-!
# Exact and vanishing-error thresholds

The capped error exponent selects a unique point of the profile. The
endpoint includes exact union, and the one-sided formulation even
allows zero and positive error budgets to alternate.
-/
namespace Typical.Profile
open Finset Extensions Moments Packing Signal Induced Trim Filter
open scoped Classical Topology
noncomputable section
variable {k : ℕ} {α b γ ε Γ δ : ℝ} {err : ℕ → ℝ} {M : ℕ → ℕ}

def Sharp (k : ℕ) (M : ℕ → ℕ) (err : ℕ → ℝ) (d : ℝ) :=
  Lower k M err d ∧ Upper k M err d

theorem exact_threshold (hk : 2 ≤ k) (ha : 0 ≤ α) (hroom : 3 ≤ k ∨ α < Real.log 2)
    (hM : ∀ᶠ n in atTop, 0 < M n)
    (rate : Tendsto (fun n : ℕ => Real.log (M n) / scale k n) atTop (𝓝 α)) :
    Sharp k M (fun _ => 0) (cost k α (boundary k)) :=
  ⟨exact_lower hk ha hroom rate,
    upper_profile hk ha (boundary_gt hk).le hM (Eventually.of_forall fun _ => le_rfl)
      (Or.inl rfl) rate⟩

theorem sharp_profile (hk : 2 ≤ k) (ha : 0 ≤ α) (hroom : 3 ≤ k ∨ α < Real.log 2)
    (hb : 1 ≤ b) (hb' : b ≤ boundary k)
    (hM : ∀ᶠ n in atTop, 0 < M n)
    (hd : δ < 1) (he : ∀ᶠ n in atTop, 0 ≤ err n ∧ err n ≤ δ)
    (hs : AtMost k b err) (hl : b = boundary k ∨ AtLeast k b err)
    (rate : Tendsto (fun n : ℕ => Real.log (M n) / scale k n) atTop (𝓝 α)) :
    Sharp k M err (cost k α b) := by
  refine ⟨?_,upper_profile hk ha hb hM (he.mono fun _ h => h.1) hl rate⟩
  rcases hb.eq_or_lt with h|h
  · subst b
    have hd₀ : 0 ≤ δ := by obtain ⟨_,h,h'⟩ := he.exists; exact h.trans h'
    rw [cost,div_one]
    exact fun _ he' D => lower_variable hk ha hd₀ hd he' rate D err (he.mono fun _ h => h.2)
  exact lower_profile hk ha hroom h hb' hs rate

def ErrorLimit (k : ℕ) (err : ℕ → ℝ) (Γ : ℝ) :=
  Tendsto (fun n => -Real.log (err n)/speed k n) atTop (𝓝 Γ)

theorem error_pair (hk : 2 ≤ k) (he : ∀ᶠ n in atTop, 0 < err n)
    (hlim : ErrorLimit k err Γ) (h₁ : 1 ≤ b) (h₂ : b ≤ boundary k) (hb : gap k b = min Γ (shape k 1)) :
    AtMost k b err ∧ (b = boundary k ∨ AtLeast k b err) := by
  unfold ErrorLimit at hlim
  constructor
  · intro c hc
    have hc' := hc.trans_le (hb.le.trans (min_le_left _ _))
    filter_upwards [he,hlim.eventually_const_lt hc',
      (speed_top hk).eventually_gt_atTop 0] with n hn hh hs
    have hv := (lt_div_iff₀ hs).mp hh
    rw [sizeExp,← Real.exp_log hn,Real.exp_le_exp]
    linarith
  · by_cases h : b = boundary k
    · exact Or.inl h
    by_cases h' : Γ ≤ shape k 1
    · right
      intro c hc
      rw [hb,min_eq_left h'] at hc
      filter_upwards [he,hlim.eventually_lt_const hc,
        (speed_top hk).eventually_gt_atTop 0] with n hn hh hs
      have hv := (div_lt_iff₀ hs).mp hh
      rw [sizeExp,← Real.exp_log hn,Real.exp_le_exp]
      linarith
    rw [min_eq_right (le_of_not_ge h')] at hb
    have hx := strict hk h₁ (lt_of_le_of_ne h₂ h)
    rw [shape_boundary hk] at hx
    unfold gap at hb
    exfalso
    linarith

theorem choose_b (hk : 2 ≤ k) (hΓ : 0 ≤ Γ) :
    ∃! b, 1 ≤ b ∧ b ≤ boundary k ∧ gap k b = min Γ (shape k 1) := by
  have hb := boundary_gt hk
  have hpos := strict hk le_rfl hb
  rw [shape_boundary hk] at hpos
  have hc : Continuous (gap k) := continuous_const.sub (shape_continuous k)
  have h₁ : gap k 1 ≤ min Γ (shape k 1) := by rw [gap,sub_self]; exact le_min hΓ hpos.le
  have h₂ : min Γ (shape k 1) ≤ gap k (boundary k) := by
    rw [gap,shape_boundary hk,sub_zero]
    exact min_le_right _ _
  obtain ⟨b,⟨hb₁,hb₂⟩,h⟩ := intermediate_value_Icc hb.le hc.continuousOn
    (show min Γ (shape k 1) ∈ Set.Icc _ _ from ⟨h₁,h₂⟩)
  refine ⟨b,⟨hb₁,hb₂,h⟩,?_⟩
  rintro x ⟨hx,_,hx'⟩
  unfold gap at h hx'
  rcases lt_trichotomy x b with hlt|he|hgt
  · linarith [strict hk hx hlt]
  · exact he
  · linarith [strict hk hb₁ hgt]


/-- For positive errors with a finite limiting exponent, the equation
has exactly one solution in the displayed interval. Every such solution
gives the sharp coefficient. -/
theorem error_threshold (hk : 2 ≤ k) (ha : 0 ≤ α) (hroom : 3 ≤ k ∨ α < Real.log 2)
    (hM : ∀ᶠ n in atTop, 0 < M n)
    (hd : δ < 1) (he : ∀ᶠ n in atTop, 0 < err n ∧ err n ≤ δ)
    (hΓ : 0 ≤ Γ) (hlim : ErrorLimit k err Γ)
    (rate : Tendsto (fun n : ℕ => Real.log (M n) / scale k n) atTop (𝓝 α)) :
    (∃! b, 1 ≤ b ∧ b ≤ boundary k ∧ gap k b = min Γ (shape k 1)) ∧
    ∀ b, 1 ≤ b → b ≤ boundary k → gap k b = min Γ (shape k 1) →
      Sharp k M err (cost k α b) := by
  refine ⟨choose_b hk hΓ,?_⟩
  intro b h₁ h₂ hb
  obtain ⟨hs,hl⟩ := error_pair hk (he.mono fun _ h => h.1) hlim h₁ h₂ hb
  exact sharp_profile hk ha hroom h₁ h₂ hM hd
    (he.mono fun _ h => ⟨h.1.le,h.2⟩) hs hl rate

theorem separation (hk : 2 ≤ k) (ha : 0 < α) :
    Real.exp (-(k:ℝ)*α) < cost k α (boundary k) := by
  have hb := boundary_gt hk
  have hp : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left (div_lt_self ha hb) (neg_neg_of_pos hp))

end
end Typical.Profile
