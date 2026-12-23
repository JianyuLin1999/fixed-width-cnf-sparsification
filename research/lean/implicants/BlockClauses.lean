import BlockClauseCost

/-!
# A quantitative stability theorem for signed CNFs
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

variable {ι : Type*} {I : Finset ι} {E' F' : ι → Finset (Lit V)} {L : Graph (Lit V)}

/-- Each pair of clauses contributes a multiplicative gain. Different pairs
need disjoint literal sets. They may use the same variable with opposite signs. -/
theorem clauses (hk : 0 < k) (hr : ∀ E ∈ L, E.card ≤ k) (hc : ∀ E ∈ L, coherent E)
    (hw : ∀ E ∈ L, E ⊆ literals W) (he : ∀ i, E' i ∈ L) (hf : ∀ i, F' i ∈ L)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (E' i ∪ F' i) (E' j ∪ F' j)) :
    (∏ i ∈ I, gain k (pairLoss k (E' i) (F' i))) * (∑ R ∈ primes L W, scalar k ^ R.card)
      ≤ (countSat L W:ℝ)/2^W.card := by
  let B (i : ι) := pairScreen (hr _ (he i)) (hr _ (hf i))
  have hi (i : ι) : (B i).support ⊆ E' i ∪ F' i := pair_inside ..
  have hh : separateSites B I := fun i hit j hj h => (hd i hit j hj h).mono (hi i) (hi j)
  have hW : ∀ i ∈ I, (B i).support ⊆ literals W := fun i _ =>
    (hi i).trans (union_subset (hw _ (he i)) (hw _ (hf i)))
  have ht : ∀ R ∈ primes L W, ∀ i ∈ I, (B i).accepts R := by
    intro R hR i _
    obtain ⟨hm,hs,_⟩ := (prime_iff hc).mp (mem_filter.mp hR).2
    exact compatible _ _ hm (hs _ (he i)) (hs _ (hf i))
  simpa only [B,pair_loss] using packed_primes hk hh hW hr hc ht

theorem one_pair_gain (hk : 0 < k) (hr : ∀ E ∈ L, E.card ≤ k) (hc : ∀ E ∈ L, coherent E)
    (hw : ∀ E ∈ L, E ⊆ literals W) {E F : Finset (Lit V)} (he : E ∈ L) (hf : F ∈ L) :
    gain k (pairLoss k E F) * (∑ R ∈ primes L W, scalar k ^ R.card) ≤
      (countSat L W:ℝ)/2^W.card := by
  have hd : ∀ i ∈ ({()} : Finset Unit), ∀ j ∈ ({()} : Finset Unit), i ≠ j →
      Disjoint (E ∪ F) (E ∪ F) := fun i _ j _ h => (h (Subsingleton.elim _ _)).elim
  simpa only [prod_singleton] using clauses hk hr hc hw
    (E':=fun _ : Unit => E) (F':=fun _ => F) (fun _ => he) (fun _ => hf) hd

end Stability

end
end Flagship.Containers.Routing.Transversal
