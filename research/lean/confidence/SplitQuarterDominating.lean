import SplitQuarterBound
import SplitGridSharp

/-!
# Independent dominating sets at threshold four
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T : ℝ}
variable {m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j k l o : I}

/-- A 4-dominating independent family with complement size at most d. -/
theorem DominatingIndependent.four {R : V → V → Prop} {d : ℕ} {F : Finset (Finset V)}
    (h : DominatingIndependent W R 4 d F) : F.card ≤ 2^(d/4) := by
  have hg : OnGrid (fun _ : V => (1:ℝ)/4) 4 := fun _ => ⟨1,by norm_num⟩
  simpa using (h.family (by decide)).quarter hg (quotient_level (by decide) d) univ

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
