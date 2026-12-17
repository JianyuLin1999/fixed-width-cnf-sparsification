import UnboundedRate

/-!
# An enlarged leaf allowance on the original dictionary scale
-/
namespace Robust.Wide
open Finset Filter Scale Typical Typical.Budget Typical.ProjectedDictionary Flagship.Projected Flagship.Grouping
open scoped Classical Topology
noncomputable section
variable {V : Type} {n k w p a u v : ℕ} {s x b δ : ℝ}


open Robust.Design Robust.Cube

def Reserve (n k : ℕ) (s b : ℝ) :=
  ∀ D : Dictionary n, (D.card:ℝ) ≤ Real.exp (b*demand n k (level n s)) →
    ∃ H : Graph n k, Occurs H ∧
      ∀ (M : ℕ) (e : ℝ), (M:ℝ) ≤ Real.exp (s+allowance n s) → e < 1-(n:ℝ)⁻¹ →
        ¬represents D M e (solutions (edges n k) H)

theorem reserve_aux {ρ : ℝ} (hk : 2 ≤ k) (hp : 0 < ρ) (hs : ρ ≤ 1/100) :
    ∃ c b : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < b ∧ b ≤ 1 ∧ ∀ᶠ n : ℕ in atTop,
      ∀ s : ℝ, s ≤ c*n → 1 ≤ Scale.ratio n s ∧ Reserve n k s b := by
  obtain ⟨D,W,T,hw,ht,htu⟩ := tuned k hp hs
  obtain ⟨C,hc,Y,hy,hg⟩ := geometry k W ht (by positivity : 0 < ρ/128)
  obtain ⟨c,h₁,h₂,h₃⟩ := large (hy.trans (le_max_left Y (factor C k)⁻¹))
  refine ⟨c,factor C k,h₁,h₂,factor_pos k hc,factor_le k hc,?_⟩
  filter_upwards [h₃,eventually_ge_atTop (2*k),eventually_gt_atTop 0] with n hn hn' hnp
  intro s h
  obtain ⟨hr,hx⟩ := hn s h
  obtain ⟨hx₁,hx₂⟩ := max_le_iff.mp hx
  obtain ⟨t,w,hT,hW,h₀⟩ := hg n s hn' hr hx₁
  refine ⟨hr,?_⟩
  intro dict hd
  have h' : Placement k n t w s (ρ/64) C := by
    refine ⟨h₀.names,h₀.count,h₀.reach,h₀.height,?_⟩
    linarith only [h₀.budget,show 0 ≤ ρ*((t:ℝ)*w) by positivity]
  obtain ⟨H,hH,hπ,_,hh⟩ := local_rates hk hnp hc (hy.trans hx₁) hx₂ (hw.trans hW)
    (htu _ _ hT hW) h' dict hd
  have hτ : s+allowance n s+1+Real.log n ≤ ρ/64*((t:ℝ)*w) := by
    unfold allowance
    linarith only [h₀.budget]
  exact ⟨H,hH,no_union (by omega) hnp (Real.exp_pos _).le hπ (paid_union hnp hp hτ) hh⟩

theorem reserve_all (hk : 2 ≤ k) :
    ∃ c b : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < b ∧ b ≤ 1 ∧ ∀ᶠ n : ℕ in atTop,
      ∀ s : ℝ, s ≤ c*n → 1 ≤ Scale.ratio n s ∧ Reserve n k s b :=
  reserve_aux hk (by norm_num : (0:ℝ)<1/100) le_rfl

end
end Robust.Wide
