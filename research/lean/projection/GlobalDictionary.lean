import AbsorbPadding

/-!
# The all-scale relative dictionary obstruction
-/
namespace Robust.Scale
open Finset Filter Design Flagship.Grouping
open scoped Classical Topology
noncomputable section
variable {k n t w W : ℕ} {s x c C T α : ℝ}

open Typical Robust.Cube
variable {ρ : ℝ} {D : ℕ}

def Hard (n k : ℕ) (s c : ℝ) :=
  ∀ D : Dictionary n, (D.card:ℝ) ≤ Real.exp (c*demand n k (level n s)) →
    ∃ H : Graph n k, Occurs H ∧
      ∀ (M : ℕ) (δ : ℝ), (M:ℝ) ≤ Real.exp s → δ < 1-(n:ℝ)⁻¹ →
        ¬represents D M δ (solutions (edges n k) H)

theorem local_rates (hk : 2 ≤ k) (hn : 0 < n) (hC : 1 ≤ C)
    (hx : 1 ≤ level n s) (he : (factor C k)⁻¹ ≤ level n s)
    (hw : 5 ≤ w) (ht : Tuning k t w ρ D)
    (h₀ : Placement k n t w s (ρ/64) C) (dict : Dictionary n)
    (hc : (dict.card:ℝ) ≤ Real.exp (factor C k*demand n k (level n s))) :
    ∃ H : Graph n k, Occurs H ∧ accuracy ρ t w ≤ cut ρ t w ∧
      2*Real.exp s*cut ρ t w ≤ (n:ℝ)⁻¹ ∧
      ∀ W ∈ dict, Inaccurate (cut ρ t w) (accuracy ρ t w) (solutions (edges n k) H) W := by
  obtain ⟨F,hF⟩ := physical hk hw ht.many h₀.names
  have h₁ := hF ρ D ht
  obtain ⟨hlog,hπ⟩ := ready hk hw ht
  have h₂ := absorbed hk (factor_pos k hC) hx he (level_le n s)
  have h₃ := bill_le hk hC hx h₀ hlog
  have hu := padding h₂ h₃ ht.small dict hc
  rw [← mul_assoc] at hu
  obtain ⟨H,hH,hh⟩ := h₁.lower dict hu
  exact ⟨H,h₁.occurs H hH,hπ,paid_union hn ht.pos h₀.budget,hh⟩

theorem no_union {π τ : ℝ} {dict : Dictionary n} {H : Graph n k}
    (hk : 0 < k) (hn : 0 < n) (hp : 0 ≤ π) (hπ : π ≤ τ)
    (hτ : 2*Real.exp s*τ ≤ (n:ℝ)⁻¹)
    (hh : ∀ W ∈ dict, Inaccurate τ π (solutions (edges n k) H) W)
    (M : ℕ) (δ : ℝ) (hm : (M:ℝ) ≤ Real.exp s) (hd : δ < 1-(n:ℝ)⁻¹) :
    ¬represents dict M δ (solutions (edges n k) H) := by
  have h₁ := hp.trans hπ
  have he := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm
    (by norm_num : (0:ℝ) ≤ 2)) h₁).trans hτ
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact impossible h₁ hp (empty_clique hk H) hh (by linarith only [he,hd])
    ((mul_le_mul_of_nonneg_left hπ (by positivity)).trans (he.trans (inv_le_one_of_one_le₀ hn')))

theorem global_aux (hk : 2 ≤ k) (hp : 0 < ρ) (hs : ρ ≤ 1/100) :
    ∃ c b : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < b ∧ b ≤ 1 ∧ ∀ᶠ n : ℕ in atTop,
      ∀ s : ℝ, s ≤ c*n → 1 ≤ level n s ∧ b⁻¹ ≤ level n s ∧ Hard n k s b := by
  obtain ⟨D,W,T,hw,ht,htu⟩ := tuned k hp hs
  obtain ⟨C,hc,Y,hy,hg⟩ := geometry k W ht (by positivity : 0 < ρ/64)
  obtain ⟨c,h₁,h₂,h₃⟩ := large (hy.trans (le_max_left Y (factor C k)⁻¹))
  refine ⟨c,factor C k,h₁,h₂,factor_pos k hc,factor_le k hc,?_⟩
  filter_upwards [h₃,eventually_ge_atTop (2*k),eventually_gt_atTop 0] with n hn hn' hnp
  intro s h
  obtain ⟨hr,hx⟩ := hn s h
  obtain ⟨hx₁,hx₂⟩ := max_le_iff.mp hx
  obtain ⟨t,w,hT,hW,h₀⟩ := hg n s hn' hr hx₁
  refine ⟨hy.trans hx₁,hx₂,?_⟩
  intro dict hd
  obtain ⟨H,hH,hπ,hτ,hh⟩ := local_rates hk hnp hc (hy.trans hx₁) hx₂ (hw.trans hW)
    (htu _ _ hT hW) h₀ dict hd
  exact ⟨H,hH,no_union (by omega) hnp (Real.exp_pos _).le hπ hτ hh⟩

theorem global_lower (hk : 2 ≤ k) :
    ∃ c b : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < b ∧ b ≤ 1 ∧ ∀ᶠ n : ℕ in atTop,
      ∀ s : ℝ, s ≤ c*n → 1 ≤ level n s ∧ b⁻¹ ≤ level n s ∧ Hard n k s b :=
  global_aux hk (by norm_num : (0:ℝ) < 1/100) le_rfl

end
end Robust.Scale
