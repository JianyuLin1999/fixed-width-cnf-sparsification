import SpanningExponent

/-!
# Degree universality above the exponent from the preparatory input
-/
namespace Flagship.Containers.Routing.Universality
open Finset Function Fragments Sprinkle Filter
open scoped Classical Topology
noncomputable section
variable {n i j k l m Δ : ℕ} {p q x y z u a b d t δ ρ α ε ω : ℝ}

theorem degree_error (n Δ : ℕ) (p : ℝ) :
    degreeSuccess n Δ p = 1 - universalError n Δ (((Δ:ℝ)+1)/2) p := by
  have he : (fun G : Host n => mark (AllDegree G Δ)) =
      fun G => (1:ℝ) + (-1)*mark (¬Universal G Δ (((Δ:ℝ)+1)/2)) := by
    funext G
    have hh : Universal G Δ (((Δ:ℝ)+1)/2) ↔ AllDegree G Δ :=
      ⟨fun h H hm hd => h H hm hd (degree_one hm hd),
        fun h H hm hd _ => h H hm hd⟩
    by_cases h : AllDegree G Δ <;> simp [hh,h]
  unfold degreeSuccess universalError
  rw [he,coin_plus (pairs n) p (fun _ => (1:ℝ)),coin_fixed]
  have hk (f : Host n → ℝ) :
      coin (pairs n) p (fun G => (-1)*f G) = (-1) * coin (pairs n) p f := by
    simpa using coin_linear (pairs n) p (-1) 0 f f
  rw [hk (fun G => mark (¬Universal G Δ (((Δ:ℝ)+1)/2)))]
  ring

theorem degree_upper (hΔ : 2 ≤ Δ) (he : 0 < ε) (hprep : Preparatory Δ)
    (p : ℕ → ℝ) (hp : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-2/((Δ:ℝ)+1)+ε) ≤ p n ∧ p n ≤ 1) :
    Tendsto (fun n => degreeSuccess n Δ (p n)) atTop (𝓝 1) := by
  have hh : 1 ≤ ((Δ:ℝ)+1)/2 := by
    have hm : 2 ≤ (Δ:ℝ) := by exact_mod_cast hΔ
    linarith
  have hl := spanning hΔ hh he hprep p (by
    rw [show -1/(((Δ:ℝ)+1)/2) = -2/((Δ:ℝ)+1) by field_simp]
    exact hp)
  have h₀ := tendsto_const_nhds (x := (1:ℝ)) |>.sub hl
  simpa only [sub_zero,degree_error] using h₀

end
end Flagship.Containers.Routing.Universality
