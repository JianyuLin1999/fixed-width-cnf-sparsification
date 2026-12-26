import SplitCapWitness
import SplitWidthStructure

/-!
# A label with disjoint witnesses at every large row containing it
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

theorem Failure.small_witness (a : Failure W w f T J m)
    (hv : v₀ ∈ large W f J) :
    ∃ i ∈ J, ∃ A ⊆ minor W f J ∩ pool W f J (omissions f J v₀),
      1 ≤ mass w A ∧ Disjoint A (f i) := by
  obtain ⟨hl,hb⟩ := mem_filter.mp hv
  have hp := (mem_filter.mp hl).2
  obtain ⟨i,hi,hs⟩ := a.largeOpp_exists hp hb
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  refine ⟨i,hi,pool W f J (omissions f J v₀) \ f i,?_,?_,
    disjoint_sdiff_self_right.symm⟩
  · intro v hv
    obtain ⟨hu,hv⟩ := mem_sdiff.mp hv
    have hw := (mem_core.mp (mem_sdiff.mp hu).1).1
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hw,(hp.neighbor hu).1⟩,
      fun hh => hv (hs (mem_inter.mpr ⟨hh,hu⟩))⟩,hu⟩
  rw [pool_charge hi]
  exact a.fam.charge hp hi hn

theorem Failure.second_witness (a : Failure W w f T J m)
    (hv : v₀ ∈ large W f J) :
    ∃ i ∈ J, ∀ u ∈ large W f J \ f i,
      2 ≤ skewMass w f J (minor W f J) + 2*feed W w f J v₀ + 2*feed W w f J u := by
  obtain ⟨i,hi,A,ha,hA,hd⟩ := a.small_witness hv
  refine ⟨i,hi,?_⟩
  intro u hu
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
  obtain ⟨j,_,B,hb,hB,_⟩ := a.small_witness hu
  apply a.two_sides ha hb hA hB
  exact hd.mono_right fun _ hh =>
    core_in (mem_omissions.mpr ⟨hi,hn⟩) (mem_sdiff.mp (mem_inter.mp (hb hh)).2).1

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
