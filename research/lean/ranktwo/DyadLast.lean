import DyadFloor

/-!
# Derivative test after the last nonnegative value
-/
namespace Flagship.Containers.Routing.Precision.Dyad
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}
variable {σ θ η ρ θ₀ B₁ U₀ α₀ b₀ x₀ : ℝ} {y₀ : V}
open Real

theorem descending {F g : ℝ → ℝ} (hu : u ≤ t) (h₀ : 0 ≤ F u) (h₁ : F t < 0)
    (hd : ∀ x ∈ Set.Icc u t, HasDerivAt F (g x) x) :
    ∃ x ∈ Set.Icc u t, F x < 0 ∧ g x < 0 := by
  have hc : ContinuousOn F (Set.Icc u t) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  let D := Set.Icc u t ∩ F ⁻¹' Set.Ici 0
  have hk : IsCompact D :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      Set.inter_subset_left
  obtain ⟨y,hy,he⟩ := hk.exists_isMaxOn (f:=id) ⟨u,⟨le_rfl,hu⟩,h₀⟩ continuousOn_id
  obtain ⟨⟨hy₁,hy₂⟩,hy₃⟩ := hy
  change 0 ≤ F y at hy₃
  have hl : y < t := hy₂.lt_of_ne (by rintro rfl; exact h₁.not_ge hy₃)
  have hi : Set.Icc y t ⊆ Set.Icc u t := Set.Icc_subset_Icc_left hy₁
  obtain ⟨x,hx,hh⟩ := exists_deriv_eq_slope F hl (hc.mono hi) fun a ha =>
    (hd _ (hi (Set.Ioo_subset_Icc_self ha))).differentiableAt.differentiableWithinAt
  have hx' := hi (Set.Ioo_subset_Icc_self hx)
  refine ⟨x,hx',lt_of_not_ge (fun hn => hx.1.not_ge (he (show x ∈ D from ⟨hx', hn⟩))),?_⟩
  rw [←(hd x hx').deriv,hh]
  exact div_neg_of_neg_of_pos (by linarith) (by linarith)

end
end Flagship.Containers.Routing.Precision.Dyad
