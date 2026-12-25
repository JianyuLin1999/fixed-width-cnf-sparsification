import DyadLast

/-!
# A derivative test allowing a one-sided continuous endpoint
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {a b c d h k m p q r s t u x y z θ δ T : ℝ}

theorem lastDrop {F g : ℝ → ℝ} (hu : u ≤ t) (h₀ : 0 ≤ F u) (h₁ : F t < 0)
    (hc : ContinuousOn F (Set.Icc u t))
    (hd : ∀ x ∈ Set.Ioo u t, HasDerivAt F (g x) x) :
    ∃ x ∈ Set.Ioo u t, F x < 0 ∧ g x < 0 := by
  let D := Set.Icc u t ∩ F ⁻¹' Set.Ici 0
  have hk : IsCompact D :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      Set.inter_subset_left
  obtain ⟨y,hy,he⟩ := hk.exists_isMaxOn (f:=id) ⟨u,⟨le_rfl,hu⟩,h₀⟩ continuousOn_id
  obtain ⟨⟨hy₁,hy₂⟩,hy₃⟩ := hy
  change 0 ≤ F y at hy₃
  have hl : y < t := hy₂.lt_of_ne (by rintro rfl; exact h₁.not_ge hy₃)
  have hi : Set.Ioo y t ⊆ Set.Ioo u t := Set.Ioo_subset_Ioo_left hy₁
  obtain ⟨x,hx,hh⟩ := exists_deriv_eq_slope F hl
    (hc.mono (Set.Icc_subset_Icc_left hy₁)) fun a ha =>
      (hd _ (hi ha)).differentiableAt.differentiableWithinAt
  have hx' := hi hx
  refine ⟨x,hx',lt_of_not_ge (fun hn =>
    hx.1.not_ge (he (show x ∈ D from ⟨Set.Ioo_subset_Icc_self hx', hn⟩))),?_⟩
  rw [←(hd x hx').deriv,hh]
  exact div_neg_of_neg_of_pos (by linarith) (by linarith)

theorem rising {F g : ℝ → ℝ} (hu : u ≤ t)
    (hd : ∀ x ∈ Set.Icc u t, HasDerivAt F (g x) x)
    (hg : ∀ x ∈ Set.Icc u t, 0 ≤ g x) : F u ≤ F t := by
  by_contra! hh
  obtain ⟨x,hx,_,hx'⟩ := descending (F:=fun x => F x - F u) (g:=g) hu
    (by simp) (sub_neg.mpr hh) fun x hx => (hd x hx).sub_const _
  exact hx'.not_ge (hg _ hx)

theorem up {F g : ℝ → ℝ} (ht : 0 ≤ t) (h0 : 0 ≤ F 0)
    (hd : ∀ x, 0 ≤ x → HasDerivAt F (g x) x)
    (hg : ∀ x, 0 ≤ x → 0 ≤ g x) : 0 ≤ F t :=
  h0.trans (rising ht (g:=g) (fun x hx => hd x hx.1) fun x hx => hg x hx.1)

end
end Flagship.Containers.Routing.Precision.Dyad.Exact
