import BlockRow

/-!
# Reveal a single coordinate of the product sample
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

theorem expose (hv : v ∉ W) (p : V → ℝ) (f : Finset V → ℝ) :
    mean (insert v W) p f = (1 - p v) * mean W p f +
      p v * mean W p (fun Q => f (insert v Q)) := by
  unfold mean
  rw [sum_powerset_insert hv,mul_sum,mul_sum]
  congr 1
  · refine sum_congr rfl fun Q hQ => ?_
    have ht : v ∉ Q := fun h => hv (mem_powerset.mp hQ h)
    have he : (insert v W) \ Q = insert v (W \ Q) := by
      ext u
      by_cases hu : u = v <;> simp [hu,ht]
    rw [weight,weight,he,prod_insert (by simp [hv])]
    ring
  refine sum_congr rfl fun Q hQ => ?_
  have ht : v ∉ Q := fun h => hv (mem_powerset.mp hQ h)
  have he : (insert v W) \ (insert v Q) = W \ Q := by
    ext u
    by_cases hu : u = v <;> simp [hu,hv]
  dsimp only
  rw [weight,weight,he,prod_insert ht]
  ring

theorem mean_const (W : Finset V) (p : V → ℝ) (d : ℝ) :
    mean W p (fun _ => d) = d := by
  rw [mean,←sum_mul,Rounding.total,one_mul]

theorem nonnegative (hp : Valid p) (hf : ∀ Q ⊆ W, 0 ≤ f Q) :
    0 ≤ mean W p f :=
  sum_nonneg fun Q hQ => mul_nonneg (Rounding.nonneg hp ..) (hf Q (mem_powerset.mp hQ))

theorem expose_erase (hv : v ∈ W) (p : V → ℝ) (f : Finset V → ℝ) :
    mean W p f = (1 - p v) * mean (W.erase v) p f +
      p v * mean (W.erase v) p (fun Q => f (insert v Q)) := by
  simpa only [insert_erase hv] using expose (notMem_erase v W) p f

end
end Flagship.Containers.Routing.Transversal
