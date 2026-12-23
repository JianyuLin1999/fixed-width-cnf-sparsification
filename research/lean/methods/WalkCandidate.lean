import WalkEvents

/-!
# A center that can cover the sampled family at a small price
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


namespace Gates
variable {j : ℕ} {i : Fin n} {u : Fin k} {T : Finset (Fin n)}

def candidate (j : ℕ) (i : Fin n) (b : Site n k → ℕ) : Prop :=
  b (center k i) ≤ j ∧ ∀ u : Fin k, broken b i u

def bad (j : ℕ) (i : Fin n) (b : Site n k → ℕ) : ℝ :=
  if candidate j i b then 0 else 1

def success (m n k j : ℕ) := rare m j * collapse m n k

theorem bad_formula (j : ℕ) (i : Fin n) (b : Site n k → ℕ) :
    bad j i b = 1-small j (b (center k i)) * ∏ u : Fin k, lossFlag i u b := by
  by_cases hc : b (center k i) ≤ j
  · by_cases hu : ∀ u : Fin k, broken b i u
    · simp [bad,candidate,hc,hu,small,lossFlag]
    have h : ¬candidate j i b := fun h => hu h.2
    push Not at hu
    obtain ⟨u,hu⟩ := hu
    rw [bad,if_neg h,prod_eq_zero (mem_univ u) (by simp [lossFlag,hu]),mul_zero,sub_zero]
  simp [bad,candidate,small,hc]

theorem center_local (j k : ℕ) (i : Fin n) :
    localTo {center k i} (fun b => small j (b (center k i))) := by
  intro b d h
  exact congrArg (small j) (h _ (mem_singleton_self _))

theorem separate_center (i : Fin n) (k : ℕ) :
    Disjoint {center k i} (garden k i) := by
  refine disjoint_left.mpr fun v hv hg => ?_
  obtain rfl := mem_singleton.mp hv
  obtain ⟨u,-,hu⟩ := mem_biUnion.mp hg
  obtain ⟨z,-,he⟩ := mem_image.mp hu
  simp [leaf,center] at he

theorem bad_mean (m n k j : ℕ) (i : Fin n) :
    avg m (bad (k:=k) j i) = 1 - success m n k j := by
  rw [show bad (k:=k) j i = fun b => 1-small j (b (center k i)) *
    ∏ u : Fin k, lossFlag i u b from funext (bad_formula j i),avg_sub,
    factorize (separate_center i k) (center_local j k i)
      (local_product univ (loss_local i)),loss_product]
  have he : avg m (fun b => small j (b (center k i))) = rare m j :=
    one_trial _ _ _
  rw [he]
  rfl

end Gates

end
end Flagship.Containers.Routing.Half.Walk
