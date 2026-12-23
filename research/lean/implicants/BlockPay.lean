import BlockBranch

/-!
# Splitting the target mass and keeping the payoff on both branches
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

def claim (A : Graph V) (q : V → ℝ) (b : Finset V → ℝ) (v : V) :=
  mass (found A v) q (addBack v b)

theorem separate (A : Graph V) (q : V → ℝ) (b : Finset V → ℝ) (v : V) :
    mass A q b = mass (remaining A v) q b + q v * claim A q b v := by
  unfold claim mass remaining found
  have hi : Set.InjOn (fun R : Finset V => R.erase v) ↑(A.filter fun R => v ∈ R) := by
    intro R hr S hs he
    exact (insert_erase (mem_filter.mp hr).2).symm.trans
      ((congrArg (insert v) he).trans (insert_erase (mem_filter.mp hs).2))
  rw [sum_image hi,mul_sum]
  refine Eq.trans (sum_filter_add_sum_filter_not A (fun R => v ∈ R)
    (fun R => product q R * b R)).symm ?_
  rw [add_comm]
  refine congrArg (_ + ·) (sum_congr rfl fun R hr => ?_)
  have hv := (mem_filter.mp hr).2
  rw [addBack,insert_erase hv,product,product,←mul_assoc,mul_prod_erase _ _ hv]

theorem claim_nn (hq : ∀ v, 0 ≤ q v) (hb : ∀ R, 0 ≤ b R) (A : Graph V) (v : V) :
    0 ≤ claim A q b v :=
  sum_nonneg fun R _ => mul_nonneg (Rounding.product_nn hq R) (hb _)

theorem fewer (hq : ∀ v, 0 ≤ q v) (hb : ∀ R, 0 ≤ b R) (hs : B ⊆ A) (v : V) :
    claim B q b v ≤ claim A q b v := by
  have ht : found B v ⊆ found A v := image_mono (fun R => R.erase v) (filter_subset_filter _ hs)
  exact sum_le_sum_of_subset_of_nonneg ht fun R _ _ =>
    mul_nonneg (Rounding.product_nn hq R) (hb _)

theorem miss_major (h : majorizes A W b f) (v : V) :
    majorizes (remaining A v) (W.erase v) b f :=
  ⟨fun Q hQ => h.1 Q (hQ.trans (erase_subset ..)),fun Q hQ R hr =>
    h.2 Q (hQ.trans (erase_subset ..)) R (mem_filter.mp hr).1⟩

theorem found_major (h : majorizes A W b f) (hv : v ∈ W) :
    majorizes (found A v) (W.erase v) (addBack v b) (addBack v f) := by
  have he (Q : Finset V) (hQ : Q ⊆ W.erase v) : insert v Q ⊆ W :=
    insert_subset hv (hQ.trans (erase_subset ..))
  refine ⟨fun Q hQ => h.1 _ (he Q hQ),?_⟩
  intro Q hQ S hs hs'
  obtain ⟨R,hR,rfl⟩ := mem_image.mp hs
  obtain ⟨hr,ht⟩ := mem_filter.mp hR
  have hh := insert_subset (mem_insert_self v Q) (hs'.trans (subset_insert v Q))
  rw [insert_erase ht] at hh
  rw [addBack,insert_erase ht]
  exact h.2 _ (he Q hQ) _ hr hh

end
end Flagship.Containers.Routing.Transversal
