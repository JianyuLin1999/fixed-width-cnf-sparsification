import SpectrumRight
import SpectrumTernary
import SpectrumFirst

/-!
# The price needed to add one to the unit-edge count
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

theorem threshold_min (hr : 2 ≤ r) (n : ℕ) :
    0 ≤ threshold r n ∧ n ≤ index r (threshold r n) := by
  have hr' : 1 ≤ r := by omega
  have h₁ : n ≤ index r n :=
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hr n)).trans
      (powers hr' le_rfl)
  have h₂ : 0 ≤ threshold r n :=
    le_csInf ⟨(n:ℝ),Nat.cast_nonneg _,h₁⟩ (fun _ hx => hx.1)
  exact ⟨h₂,(threshold_iff hr h₂ n).mp le_rfl⟩

theorem first_bounds (hm : 1 ≤ m) :
    1 + 2 / (((m:ℝ)+1)*m) ≤ threshold (m+1) (m+2) ∧
    threshold (m+1) (m+2) ≤ 1 + 1/(m:ℝ) := by
  have hr : 2 ≤ m+1 := by omega
  obtain ⟨hT,hn⟩ := threshold_min hr (m+2)
  have h₁ : 1 ≤ threshold (m+1) (m+2) := by
    by_contra! hh
    rw [below_one (by omega) hT hh] at hn
    omega
  refine ⟨?_,(threshold_iff hr (by positivity) _).mpr (extra hm)⟩
  by_contra! h
  have h₂ : ((m+1:ℕ):ℝ)*(((m+1:ℕ):ℝ)-1)*(threshold (m+1) (m+2)-1) < 2 := by
    have h₃ : threshold (m+1) (m+2)-1 < 2 / (((m:ℝ)+1)*m) := by linarith
    push_cast
    rw [add_sub_cancel_right]
    exact (lt_div_iff₀' (by positivity)).mp h₃
  rw [first (by omega) h₁ h₂] at hn
  omega

theorem first_ternary : threshold 3 4 = 3/2 := by
  have hr : 2 ≤ 3 := by decide
  obtain ⟨hT,hn⟩ := threshold_min hr 4
  apply le_antisymm
  · rw [threshold_iff hr (by norm_num)]
    exact (ternary_four le_rfl (by norm_num)).ge
  exact four_lower ((criterion (by decide) hT (n:=3)).mp hn)

end
end Flagship.Containers.Routing.Precision.Spectrum
