import BlockRigid

/-!
# Rigidity of the sharp inequality when a satisfying assignment exists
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

variable {L K : Graph (Lit V)} {P₀ Q₀ E₀ F₀ R₀ : Finset (Lit V)} {l₀ : Lit V}

def primeWeight (k : ℕ) (L : Graph (Lit V)) (W : Finset V) :=
  ∑ R ∈ primes L W, scalar k ^ R.card

omit [DecidableEq V] in
theorem weight_nn (k : ℕ) (L : Graph (Lit V)) (W : Finset V) :
    0 ≤ primeWeight k L W := sum_nonneg fun _ _ => pow_nonneg (nn k) _

theorem necessary (hk : 0 < k) (hr : ∀ E ∈ L, E.card ≤ k) (hc : ∀ E ∈ L, coherent E)
    (hw : ∀ E ∈ L, E ⊆ literals W)
    (h : primeWeight k L W = (countSat L W:ℝ)/2^W.card) (hn : countSat L W ≠ 0) :
    matching k L := by
  have hp : 0 < primeWeight k L W := by rw [h]; positivity
  have hz (E : Finset (Lit V)) (he : E ∈ L) (F : Finset (Lit V)) (hf : F ∈ L) :
      pairLoss k E F = 0 := by
    by_contra ht
    have hx : 1 < gain k (pairLoss k E F) := lt_add_of_pos_right _ (by positivity)
    have hu := one_pair_gain hk hr hc hw he hf
    rw [←h] at hu
    exact (not_le_of_gt (lt_mul_of_one_lt_left hp hx)) hu
  have hm (E : Finset (Lit V)) (he : E ∈ L) : E.card = k :=
    same (hr E he) (hz E he E he) hk
  exact ⟨hm,fun E he F hf hne => unequal (hm E he) (hm F hf) hne (hz E he F hf)⟩

end Stability

end
end Flagship.Containers.Routing.Transversal
