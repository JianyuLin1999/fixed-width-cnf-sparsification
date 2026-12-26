import SplitRange
import SplitGraph

/-!
# Upper envelope and graph coefficient on a uniform interval
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

theorem graph_curve (hT : 0 ≤ T) (ht : T ≤ m+t) (h₀ : 0 ≤ t) (hu : t < 1) :
    (index 2 T : ℝ) ≤ (2:ℝ)^m * curve t := by
  obtain ⟨W,H,w,f,hw,hr,hc,hi,ho⟩ := one_system (realize (r:=2) (by decide) hT)
  have hd : left W w f T univ ≤ T :=
    sub_le_self _ (sum_nonneg fun v _ => (hw v).le)
  simpa using (of_optima hw hr hc hi ho).curved univ h₀ hu (hd.trans ht)

theorem graph_four_ninths (hm : (m:ℝ) ≤ T) (ht : T ≤ m + 4/9) :
    index 2 T = 2^m := by
  have hT := (Nat.cast_nonneg m).trans hm
  obtain ⟨W,H,w,f,hw,hr,hc,hi,ho⟩ := one_system (realize (r:=2) (by decide) hT)
  have hd : left W w f T univ ≤ T :=
    sub_le_self _ (sum_nonneg fun v _ => (hw v).le)
  have hu : (index 2 T:ℝ) ≤ (2:ℝ)^m := by
    simpa using (of_optima hw hr hc hi ho).four_ninths univ (hd.trans ht)
  exact le_antisymm (by exact_mod_cast hu) (powers (by decide) hm)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
