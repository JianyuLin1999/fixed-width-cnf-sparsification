import JointSpectrum
import JointTally

/-!
# The first failing level and jointly covered vertices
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

variable {H G : Graph V}
open Dyad Dyad.Exact Dyad.Exact.Edit

/-- Choose the least failing integer before applying the focusing lemma. -/
theorem Family.joint_first (a : Family W w f T) (ht : T < (m:ℝ)+1)
    (hn : 2^m < J.card) :
    ∃ r ≤ m, ∃ P ⊆ J, Failure W w f T P r ∧
      ∀ k : ℕ, k < r → ∀ Q ⊆ P, left W w f T Q < (k:ℝ)+1 → Q.card ≤ 2^k := by
  have h : ∃ r : ℕ, ∃ P ⊆ J, Failure W w f T P r := by
    obtain ⟨r,_,P,hp,hf⟩ := a.extract_failure ht hn
    exact ⟨r,P,hp,hf⟩
  obtain ⟨P,hp,hf⟩ := Nat.find_spec h
  have he : Nat.find h ≤ m := by
    obtain ⟨r,hr,K,hk,hg⟩ := a.extract_failure ht hn
    exact (Nat.find_min' h ⟨K,hk,hg⟩).trans hr
  refine ⟨_,he,P,hp,hf,?_⟩
  intro k hk Q hq hz
  by_contra! hh
  obtain ⟨n,hn,R,hr,ha,_⟩ := a.focus hz hh
  exact hk.not_ge ((Nat.find_min' h ⟨R,hr.trans (hq.trans hp),ha⟩).trans hn)

theorem Failure.joint_common (a : Failure W w f T J m) (hx : u₀ ∈ living W f J)
    (hy : v₀ ∈ living W f J) :
    ∃ i ∈ J, u₀ ∈ f i ∧ v₀ ∈ f i := by
  let X := omissions f J u₀
  let Y := omissions f J v₀
  have hu : 2 * X.card < J.card := by exact_mod_cast a.row_half (mem_filter.mp hx).2
  have hv : 2 * Y.card < J.card := by exact_mod_cast a.row_half (mem_filter.mp hy).2
  by_contra hh
  have h : J ⊆ X ∪ Y := by
    intro i hi
    by_cases h₁ : u₀ ∈ f i
    · exact mem_union_right _ (mem_omissions.mpr ⟨hi,fun h₂ => hh ⟨i,hi,h₁,h₂⟩⟩)
    exact mem_union_left _ (mem_omissions.mpr ⟨hi,h₁⟩)
  have := (card_le_card h).trans (card_union_le X Y)
  omega

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
