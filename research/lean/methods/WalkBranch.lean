import WalkTilt

/-!
# The updated distribution keeps all required mixed bounds
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}
variable {O : Finset Ω} {μ : Ω → ℝ} {g : Ω → V → ℝ}

def branch (μ : Ω → ℝ) (a : ℝ) (u : V → ℝ) (g : Ω → V → ℝ) (E : Finset V)
    (v : V) (ω : Ω) :=
  μ ω * (atom a u (g ω) v * ∏ i ∈ E.erase v, factor a (g ω) i)

theorem Joint.next (hJ : Joint O μ a β c u g W)
    (hm : ∀ ω ∈ O, 0 ≤ μ ω) (ha : 0 ≤ a) (hu : ∀ i, 1 ≤ u i)
    (hc : 0 ≤ c) (hb : 0 ≤ β) (he : E ⊆ W) (hl : E.card ≤ r) (hv : v ∈ E) :
    Joint O (branch μ a u g E v) a β (c * β * (1+β)^r) u
      (fun ω => raised E (g ω)) (W.erase v) := by
  intro S hs
  have hn : v ∉ S := fun h => notMem_erase v _ (hs h)
  have ht : insert v S ⊆ W := insert_subset (he hv) (hs.trans (erase_subset _ _))
  have hi := hJ.more hm ha hu (sdiff_subset.trans he) ht (sdiff_disjoint (s := insert v S) (t := E))
  unfold branch
  simp_rw [mul_assoc (μ _),branch_identity E hn]
  simp_rw [mul_assoc (μ _)] at hi
  refine hi.trans ?_
  rw [card_insert_of_notMem hn,pow_succ]
  have hg : (1+β)^(E \ insert v S).card ≤ (1+β)^r :=
    pow_le_pow_right₀ (by linarith) ((card_le_card sdiff_subset).trans hl)
  refine (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ c * (β^S.card * β))).trans_eq ?_
  ring

theorem branch_nn (hm : ∀ ω ∈ O, 0 ≤ μ ω)
    (a : ℝ) (u : V → ℝ) (g : Ω → V → ℝ) (E : Finset V) (v : V) :
    ∀ ω ∈ O, 0 ≤ branch μ a u g E v ω := by
  intro ω hω
  unfold branch atom factor
  have := hm ω hω
  positivity

end
end Flagship.Containers.Routing.Half.Walk
