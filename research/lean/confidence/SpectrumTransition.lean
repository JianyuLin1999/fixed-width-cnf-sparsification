import JumpTransition

/-!
# An explicit right endpoint in rank three
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

theorem transition :
    ∃ C η L : ℝ, 0 < C ∧ 0 < η ∧ 0 < L ∧ ∀ T : ℝ, 1 ≤ T → T ≤ 11/7 →
      ∀ t ≥ L, ∀ strict : Bool,
        |exp (t*T)*worst 3 T t strict - (3 + exp (-(t*max 0 (3-2*T))))| ≤
          C * exp (-(t*η)) := by
  have he : Onset.theta 2 = 3/2 := by norm_num [Onset.theta]
  obtain ⟨δ,hd⟩ := Onset.zone (m:=2) le_rfl
  have h₁ := (Onset.ramp_left le_rfl hd).join (Onset.ramp_near le_rfl hd)
  have h₂ := Onset.ramp_right (T:=11/7) (m:=2) le_rfl
    (by rw [he]; norm_num) (ternary_four (by norm_num) le_rfl)
  simpa [Onset.Approx,Onset.ramp,Onset.gapAt,show (2:ℝ)+1=3 by norm_num] using h₁.join h₂

end
end Flagship.Containers.Routing.Precision.Spectrum
