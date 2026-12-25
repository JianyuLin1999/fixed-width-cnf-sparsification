import SpectrumThreshold

/-!
# Continuity of mass, relaxation across prices, and the score bound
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

open Filter Topology

omit [DecidableEq V] in
theorem mass_tendsto {u : ℕ → V → ℝ} (hu : Tendsto u atTop (𝓝 w)) (S : Finset V) :
    Tendsto (fun k => mass (u k) S) atTop (𝓝 (mass w S)) :=
  tendsto_finsetSum _ (fun v _ => tendsto_pi_nhds.mp hu v)

theorem Relaxed.shift {u : Row (n+1) → ℝ} (h : Relaxed r T δ (n+1) u)
    (ht : T ≤ x) (hd : x-T+δ ≤ ε) : Relaxed r x ε (n+1) u := by
  refine ⟨fun D => ⟨(h.1 D).1,by linarith [(h.1 D).2]⟩,?_,h.2.2.1,?_⟩
  · intro i
    obtain ⟨h₁,h₂⟩ := h.2.1 i
    constructor <;> linarith
  intro G hg
  have h₀ : (1:ℝ) ≤ ((n+1:ℕ):ℝ) := by simp
  linarith only [h.2.2.2 G hg,ht,hd,
    mul_nonneg (sub_nonneg.mpr h₀) (show 0 ≤ ε-δ by linarith)]

omit [DecidableEq V] in
theorem score_le_card {e : Finset V → ℝ} (ht : 0 ≤ t) (ha : ∀ B ∈ A, 0 ≤ e B) :
    (∑ B ∈ A, exp (-(t*e B))) ≤ A.card := by
  calc
    _ ≤ ∑ _B ∈ A, (1:ℝ) := sum_le_sum fun B hb =>
      exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht (ha B hb)))
    _ = _ := by simp

end
end Flagship.Containers.Routing.Precision.Spectrum
