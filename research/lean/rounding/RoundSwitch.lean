import RoundOdds

/-!
# Moving a whole missing set into the sample
-/
namespace Flagship.Containers.Routing.Rounding
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {q p : V → ℝ} {b : Finset V → ℝ} {f : V → V}

theorem switch (hk : 0 < k) (hq : ∀ v, 0 ≤ q v) (ht : T ⊆ W)
    (hd : Disjoint X T) :
    weight (draw q k) W X * product q T =
      weight (draw q k) W (X ∪ T) * (k:ℝ)^T.card := by
  let p := draw q k
  have hs : T ⊆ W \ X := fun v hv => mem_sdiff.mpr ⟨ht hv,disjoint_right.mp hd hv⟩
  have h₀ : (W \ X) \ T = W \ (X ∪ T) := by ext; simp; tauto
  have h₁ := prod_sdiff hs (f:=fun v => 1-p v)
  rw [h₀] at h₁
  have he : product q T * (∏ v ∈ T, (1 - p v)) =
      (k:ℝ)^T.card * ∏ v ∈ T, p v := by
    rw [product,←prod_mul_distrib,←prod_const,←prod_mul_distrib]
    exact prod_congr rfl fun v _ => odds_eq hk hq v
  unfold weight
  rw [←h₁,prod_union hd]
  unfold p at *
  linear_combination (∏ v ∈ X, draw q k v) *
    (∏ v ∈ W \ (X ∪ T), (1-draw q k v)) * he

end
end Flagship.Containers.Routing.Rounding
