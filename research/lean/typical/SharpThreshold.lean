import SharpLower
import ProjectedCost

/-!
# Dictionary threshold and its consequence for arbitrary projection

The two inequalities apply to the same uniform positive input law and
to the same notion of symmetric difference on original assignments.
-/
namespace Typical
open Filter Induced Signal
open scoped Topology
variable {k w : ℕ} {α δ ε : ℝ} {M p : ℕ → ℕ}

/-- The converse also applies when the allowed error depends on n and
is eventually bounded away from one. -/
theorem lower_variable (hk : 2 ≤ k) (hα : 0 ≤ α) (hd : 0 ≤ δ) (hd' : δ < 1)
    (he : 0 < ε) (rate : Tendsto (fun n : ℕ => Real.log (M n) / scale k n) atTop (𝓝 α))
    (D : ∀ n, Dictionary n) (err : ℕ → ℝ) (herr : ∀ᶠ n in atTop, err n ≤ δ)
    (budget : ∀ᶠ n : ℕ in atTop, ((D n).card : ℝ) ≤
      (2 : ℝ)^((Real.exp (-(k : ℝ)*α)-ε) * n.choose k)) :
    Tendsto (fun n => prob (successes (edges n k) (D n) (M n) (err n))) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (lower_sharp hk hα hd hd' he rate D budget)
  · exact Eventually.of_forall (fun _ => prob_nonneg _)
  filter_upwards [herr] with n hn
  exact success_mono hn

theorem dictionary_threshold (hk : 2 ≤ k) (hα : 0 ≤ α) (hM : ∀ᶠ n in atTop, 0 < M n)
    (rate : Tendsto (fun n : ℕ => Real.log (M n) / scale k n) atTop (𝓝 α)) :
    (∀ ε δ : ℝ, 0 < ε → 0 ≤ δ → δ < 1 → ∀ D : ∀ n, Dictionary n,
      (∀ᶠ n : ℕ in atTop, ((D n).card : ℝ) ≤
        (2 : ℝ)^((Real.exp (-(k : ℝ)*α)-ε) * n.choose k)) →
      Tendsto (fun n => prob (successes (edges n k) (D n) (M n) δ)) atTop (𝓝 0)) ∧
    (∃ (D : ∀ n, Dictionary n) (η : ℕ → ℝ),
      (∀ n, 0 < η n) ∧ Tendsto η atTop (𝓝 0) ∧
      (∀ᶠ n : ℕ in atTop, ((D n).card : ℝ) ≤
        (2 : ℝ)^((Real.exp (-(k : ℝ)*α)+η n) * n.choose k)) ∧
      Tendsto (fun n => prob (successes (edges n k) (D n) (M n) (η n))) atTop (𝓝 1) ∧
      ∀ δ : ℝ, 0 < δ →
        Tendsto (fun n => prob (successes (edges n k) (D n) (M n) δ)) atTop (𝓝 1)) :=
  ⟨fun _ _ he hd hd' D hb => lower_sharp hk hα hd hd' he rate D hb,
    upper_sharp hk hα hM rate⟩

namespace ProjectedDictionary

/-- Strong converse in normalized clause units, with unrestricted witness
types and unrestricted witness multiplicity, by mem_successes_iff. -/
theorem approximate_lower (hk : 2 ≤ k) (hw : 2 ≤ w) (hα : 0 ≤ α) (hd : 0 ≤ δ)
    (hd' : δ < 1) (he : 0 < ε)
    (rate : Tendsto (fun n : ℕ => Real.log (M n) / scale k n) atTop (𝓝 α))
    (hb : Small k w p (Real.exp (-(k:ℝ)*α)-ε)) :
    Tendsto (fun n => prob (successes (edges n k) (dict n w (p n)) (M n) δ))
      atTop (𝓝 0) := by
  apply lower_sharp hk hα hd hd' (show 0 < ε/2 by positivity) rate
  apply budget hk hw (by positivity)
  rwa [show Real.exp (-(k:ℝ)*α)-2*(ε/2) = Real.exp (-(k:ℝ)*α)-ε by ring]

end ProjectedDictionary
end Typical
