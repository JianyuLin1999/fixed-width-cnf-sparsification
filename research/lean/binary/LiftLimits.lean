import LiftBounds

/-!
# Exact width-two constants at every subpower inflation of the cover rate
-/
namespace Flagship.Binary.Lift
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l t s M N K T : ℕ} {p q ε ρ δ α β x y C D R B : ℝ}
variable {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}
open Existential Paper
variable {F G : CNF n} {μ : Law n} {a₀ : Fin l → ℕ} {ζ : ℝ} {γ : ℝ → ℝ}
variable {V V' : Piece n b} {full : Bool}
variable {P : Resource} {Q : Cost}

theorem relax {Q : ℝ → ℝ → Prop} (h : Squeezed Q ε δ C) (hd : δ ≤ α)
    (hc : 0 ≤ C) (he : 0 ≤ scale ε) : Squeezed Q ε α C := by
  refine ⟨le_trans ?_ h.1,h.2.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sub_le_sub_left hd _) hc) he
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [hd]) hc) he

theorem bounds (full : Bool) (hg : Subpower γ) (ha : 0 < α) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),
      Squeezed (FeasibleAt full clauses γ) ε α (1/8) ∧
      Squeezed (FeasibleAt full literals γ) ε α (1/4) ∧
      Squeezed (FeasibleAt full signs γ) ε α 1 ∧
      Squeezed (FeasibleAt full varPeak γ) ε α 1 := by
  let δ := min α (1/2)
  have hd : 0 < δ := by unfold δ; positivity
  have hu : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hl : δ ≤ α := min_le_left _ _
  filter_upwards [quantitative full hd hu,hg.1,hg.2 (δ/512) (by positivity),
    scale_top.eventually_ge_atTop 0] with ε hh h₁ h₂ he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hh γ h₁ h₂
  exact ⟨relax h₁ hl (by norm_num) he,relax h₂ hl (by norm_num) he,
    relax h₃ hl zero_le_one he,relax h₄ hl zero_le_one he⟩

/-- The full formula and the purely observed subformula give the same four
leading constants. The upper estimates use no witnesses. -/
theorem constants (full : Bool) (hg : Subpower γ) :
    Leading (FeasibleAt full clauses γ) (1/8) ∧
    Leading (FeasibleAt full literals γ) (1/4) ∧
    Leading (FeasibleAt full signs γ) 1 ∧
    Leading (FeasibleAt full varPeak γ) 1 := by
  refine ⟨leading (by norm_num) ?_,leading (by norm_num) ?_,
    leading zero_lt_one ?_,leading zero_lt_one ?_⟩
  · exact fun _ h => (bounds full hg h).mono fun _ he => he.1
  · exact fun _ h => (bounds full hg h).mono fun _ he => he.2.1
  · exact fun _ h => (bounds full hg h).mono fun _ he => he.2.2.1
  exact fun _ h => (bounds full hg h).mono fun _ he => he.2.2.2

end
end Flagship.Binary.Lift
