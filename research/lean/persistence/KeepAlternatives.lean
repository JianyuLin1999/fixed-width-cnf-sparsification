import KeepRows

/-!
# The available replacements at a specified pivot
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

def allows (H : Graph V) (Y : Finset V) (u : V) (R : Finset V) :=
  Legal H ((Y ∪ R).erase u)

def available (H : Graph V) (W Y : Finset V) (u : V) :=
  (blocked H W Y).filter fun v => allows H Y u {v}

theorem allows_sub (ha : allows H Y u R) (hs : P ⊆ R) : allows H Y u P :=
  legal_sub ha (erase_subset_erase _ (union_subset_union (Subset.refl _) hs))

theorem in_available (hs : R ⊆ blocked H W Y) (ha : allows H Y u R) :
    R ⊆ available H W Y u :=
  fun _ hv => mem_filter.mpr ⟨hs hv,allows_sub ha (singleton_subset_iff.mpr hv)⟩

def sumAt (H : Graph V) (W Y : Finset V) (q : V → ℝ) (u : V) :=
  ∑ R ∈ (available H W Y u).powerset,
    product q R * (if 2 ≤ R.card ∧ allows H Y u R then 1 else 0)

def sumOn (H : Graph V) (W : Finset V) (z w : V → ℝ)
    (g : Finset V → V → ℝ) :=
  volume W z fun Y => okay H Y * ∑ u ∈ Y, w u * g Y u

theorem all_blocked (H : Graph V) (W Y : Finset V) (q : V → ℝ) (u : V) :
    sumAt H W Y q u = ∑ R ∈ (blocked H W Y).powerset,
      product q R * (if 2 ≤ R.card ∧ allows H Y u R then 1 else 0) := by
  refine sum_subset (powerset_mono.mpr (filter_subset ..)) ?_
  intro R hr hn
  have h : ¬allows H Y u R := fun ha =>
    hn (mem_powerset.mpr (in_available (mem_powerset.mp hr) ha))
  simp [h]

theorem by_pivot (H : Graph V) (W : Finset V) (z q w : V → ℝ) :
    fanSum H W z q w = sumOn H W z w fun Y u => sumAt H W Y q u := by
  unfold fanSum transform sumOn volume
  simp only [support_eq,all_blocked]
  refine sum_congr rfl fun Y _ => congrArg (product z Y * ·) (congrArg (okay H Y * ·) ?_)
  conv_rhs =>
    simp only [mul_sum]
    rw [sum_comm]
  refine sum_congr rfl fun R _ => ?_
  by_cases hc : 2 ≤ R.card
  · simp only [hc,↓reduceIte,true_and,pivots,charge,sum_filter,mul_sum,allows]
    refine sum_congr rfl fun u _ => ?_
    split <;> ring
  simp [hc]

end
end Flagship.Containers.Routing.Persistence
