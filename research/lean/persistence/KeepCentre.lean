import KeepTail

/-!
# Changing the central odds without changing the ratio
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

theorem same_leaves {g : V → ℝ} (hu : u ∉ S) (hg : ∀ v ∈ S, g v = x)
    (z : V → ℝ) (d : ℝ) (f : ℕ → ℝ → ℝ) :
    transform (spokes u S) (insert u S) z (fun _ => d) (fun R => f R.card (product g R)) =
      z u * d * ∑ R ∈ S.powerset, if 2 ≤ R.card then f R.card (x^R.card) else 0 := by
  rw [star_sum hu]
  refine congrArg (z u * d * ·) (sum_congr rfl fun R hr => ?_)
  have he : product g R = x^R.card :=
    prod_eq_pow_card (fun v hv => hg v (mem_powerset.mp hr hv))
  rw [he]

theorem leaf_gap (hu : u ∉ S) (hz : ∀ v, 0 ≤ z v) (hx : ∀ v ∈ S, z v * d = x)
    (hd : 0 < d) (hd' : d ≤ 1) :
    gap (spokes u S) (insert u S) z (fun _ => d) (fun _ => 1) =
      z u * d * ((1+x)^S.card - 1 - S.card * x) := by
  obtain ⟨hb,hr⟩ := spokes_rank hu
  rw [graph hb (fun E he => (hr E he).le) hz (fun _ => ⟨hd.le,hd'⟩) (fun _ => zero_le_one)]
  simp only [one_mul,fanSum,←large_only]
  exact same_leaves hu hx z d (fun _ y => y)

theorem leaf_cubic (hu : u ∉ S) (hx : ∀ v ∈ S, z v * d = x) :
    cubic (spokes u S) (insert u S) z (fun _ => d) (fun _ => 1) =
    z u * d * model S.card x 2 := by
  rw [leading]
  simp only [one_mul,layer]
  rw [same_leaves hu hx z d (fun j y => if j = 2 then y else 0)]
  apply congrArg (z u * d * ·)
  have he (j : ℕ) : (if 2 ≤ j then (if j = 2 then x^j else 0) else 0) =
      if j = 2 then x^j else 0 := by by_cases h : j = 2 <;> simp [h]
  simp only [he]
  rw [←sum_filter,←powersetCard_eq_filter]
  simpa only [model,nsmul_eq_mul] using sum_powersetCard 2 S (fun n => x^n)

end
end Flagship.Containers.Routing.Persistence
