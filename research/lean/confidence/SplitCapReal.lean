import SplitCapBound
import SplitUniversal

/-!
# The same cutoff for all real unit families
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {A W U X Y S F E D B Z : Finset V} {v₀ u₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

def LevelChecks : Prop :=
  ∀ {V I : Type} [DecidableEq V] {W : Finset V} {w : V → ℝ} {f : I → Finset V}
    {T : ℝ} {m : ℕ}, m ≤ 137 → Family W w f T → T < m+1 → ∀ J : Finset I, J.card ≤ 2^m

theorem level_checks_iff : LevelChecks ↔ RealAssertion := by
  constructor
  · intro test V I inst W w f T m h ht J
    let U := W ∪ J.biUnion f
    have he := h.enlarge_ground (show W ⊆ U from subset_union_left)
    by_contra! hc
    obtain ⟨n,_,R,hr,a⟩ := he.extract_failure ht hc
    have hf : ∀ i ∈ R, f i ⊆ U :=
      fun i hi _ hv => mem_union_right _ (mem_biUnion.mpr ⟨i,hr hi,hv⟩)
    have hh := test a.cutoff (he.trim a.separated hf) a.cap univ
    have hk : R.card ≤ 2^n := by simpa using hh
    exact a.size.not_ge hk
  intro test V I inst W w f T m _ h ht J
  exact test h ht J

theorem level_checks_simple : LevelChecks ↔ ∀ k, 0 < k → SimpleDISAssertion k :=
  level_checks_iff.trans (cofinal_iff.symm.trans cofinal_iff_simple)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
