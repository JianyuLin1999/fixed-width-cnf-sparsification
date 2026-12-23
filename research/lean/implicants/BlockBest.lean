import BlockPairTerms
import BlockOne

/-!
# No larger coefficient can work, even for one positive clause
-/
namespace Flagship.Containers.Routing.Transversal
open Finset Function Fragments
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b f g : Finset V → ℝ}

namespace Stability
variable {L : Graph (Lit V)} {E₁ E₂ R₀ : Finset (Lit V)} {l₁ l₂ : Lit V}

omit [DecidableEq V] in
theorem size_one (hc : coherent E₁) (hr : R₀ ∈ primes {E₁} W) :
    R₀.card = 1 := by
  have hh : ∀ E ∈ ({E₁} : Graph (Lit V)), coherent E := by simpa using hc
  have h := (prime_ready hh W _ hr).2
  obtain ⟨v,hv,ht⟩ := not_disjoint_iff.mp (h.1 E₁ (mem_singleton_self _))
  have hs : meets ({E₁} : Graph (Lit V)) {v} := by
    intro E he
    rw [mem_singleton.mp he]
    exact not_disjoint_iff.mpr ⟨v,hv,mem_singleton_self _⟩
  rw [←h.2 {v} (singleton_subset_iff.mpr ht) hs,card_singleton]

theorem best_one (hk : 0 < k) (hc : coherent E₁) (hw : E₁ ⊆ literals W) (he : E₁.card = k)
    (h : (∑ R ∈ primes {E₁} W, a ^ R.card) ≤ (countSat {E₁} W:ℝ)/2^W.card) :
    a ≤ scalar k := by
  have hh : ∀ E ∈ ({E₁} : Graph (Lit V)), coherent E := by simpa using hc
  have hu : ∀ E ∈ ({E₁} : Graph (Lit V)), E ⊆ literals W := by simpa using hw
  have hm : matching k {E₁} := by simp [matching,he]
  obtain ⟨v,hv⟩ := card_pos.mp (he.symm ▸ hk : 0 < E₁.card)
  have hs := shared hc hc hw (mem_inter.mpr ⟨hv,hv⟩)
  simp only [insert_eq_of_mem (mem_singleton_self E₁)] at hs
  rw [←sufficient hh hu hm] at h
  by_contra! hx
  have ht : primeWeight k {E₁} W < (∑ R ∈ primes {E₁} W, a ^ R.card) :=
    sum_lt_sum_of_nonempty ⟨_,hs⟩ fun R hr => by simpa only [size_one hc hr,pow_one] using hx
  exact (not_lt_of_ge h) ht

theorem best (hk : 0 < k)
    (h : ∀ L : Graph (Lit (Fin k)), (∀ E ∈ L, E.card ≤ k) → (∀ E ∈ L, coherent E) →
      (∑ R ∈ primes L univ, a ^ R.card) ≤ (countSat L univ:ℝ)/2^k) :
    a ≤ scalar k := by
  let U : Finset (Lit (Fin k)) := univ.image fun i : Fin k => (i,true)
  have hu : U.card = k := by
    unfold U
    rw [card_image_of_injective]
    · simp
    exact fun i j h => congrArg Prod.fst h
  have hc : coherent U := fun v _ => by simp [U]
  refine best_one hk hc (W:=univ) (fun l _ => (allowed _ _).mpr (mem_univ _)) hu ?_
  simpa using h {U} (by simp [hu]) (by simpa using hc)

end Stability

end
end Flagship.Containers.Routing.Transversal
