import FiberTariff

/-!
# Sharing a test across the replicas
-/
namespace Flagship.Containers.Routing.Fibers
open Finset Function Fragments Real
open Vertex
open Erasure (IdealOn Inside)
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w M T u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

def fee (A : Finset V) (q y η : ℝ) :=
  tariff A (η^7) q (η^6*q) (y/(η^6*q))

theorem discount (A : Finset V) (hq : 0 < q) (hη : 0 < η) (hu : η ≤ 1)
    (D : Finset (V × ℕ)) :
    (∏ z ∈ D, rate A q (η^6*q) z) ≤ ∏ z ∈ D, rate A q (η^5*q) z := by
  refine prod_le_prod (fun _ _ => rate_nn hq.le (by positivity) A _) ?_
  intro z _
  unfold rate split
  split
  · exact le_rfl
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hη.le hu (by decide : 5 ≤ 6)) hq.le

theorem shared_discount (hq : 0 < q) (hη : 0 < η) (hu : η ≤ 1)
    {D : Finset (V × ℕ)} (hd : shared A D) (hn : D.Nonempty) :
    (∏ z ∈ D, rate A q (η^6*q) z) ≤ η * ∏ z ∈ D, rate A q (η^5*q) z := by
  obtain ⟨i,hi⟩ := hn
  rw [←mul_prod_erase _ _ hi,←mul_prod_erase D (rate A q (η^5*q)) hi,←mul_assoc]
  apply mul_le_mul _ (discount A hq hη hu _) (prod_nonneg fun _ _ =>
    rate_nn hq.le (by positivity) A _) (mul_nonneg hη.le (rate_nn hq.le (by positivity) A i))
  simp only [rate,split,if_neg (hd i hi)]
  exact le_of_eq (by ring)

theorem pivot (A : Finset V) (hq : 0 < q) (hη : 0 < η) (hu : η ≤ 1)
    (hy : 0 < y) (hpy : y ≤ p) (i : V × ℕ) :
    y/(η^6*q) * (η^7 * rate A q (η^6*q) i) ≤ η * rate A p y i := by
  unfold rate split
  split
  · calc
      _ = η*y := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hpy hη.le
  calc
    _ = η^7*y := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_of_le_one hη.le hu (by decide : (7:ℕ) ≠ 0)) hy.le

theorem fees (A : Finset V) (hq : 0 < q) (hη : 0 < η) (hu : η ≤ 1)
    (hy : 0 < y) (hpy : y ≤ p) :
    Vertex.Charges (rate A p y) (rate A q (η^5*q)) η (fee A q y η) := by
  refine ⟨?_,hη,hu,?_,?_⟩
  · intro i
    change 0 < split _ _ _ _
    unfold split
    split <;> positivity
  · intro D
    unfold fee tariff share
    exact mul_nonneg (by positivity) (mul_nonneg (by split <;> positivity)
      (prod_nonneg fun _ _ => rate_nn hq.le (by positivity) A _))
  intro D hd i hi
  unfold fee tariff share
  rw [←mul_prod_erase _ _ hi,←mul_assoc,←mul_assoc,mul_assoc (y/_) _ (rate _ _ _ i)]
  split
  next hs =>
    have hn : (D.erase i).Nonempty := card_pos.mp (by rw [card_erase_of_mem hi]; omega)
    have he := shared_discount hq hη hu (fun z hz => hs z (mem_of_mem_erase hz)) hn
    have hp : y/(η^6*q) * (1 * rate A q (η^6*q) i) = y := by
      simp only [rate,split,if_neg (hs i hi)]
      field_simp
    rw [hp,show rate A p y i = y from if_neg (hs i hi),mul_comm η y,mul_assoc y]
    exact mul_le_mul_of_nonneg_left he hy.le
  exact mul_le_mul (pivot A hq hη hu hy hpy i) (discount A hq hη hu _)
    (prod_nonneg fun _ _ => rate_nn hq.le (by positivity) A _)
    (mul_nonneg hη.le (rate_nn (hy.le.trans hpy) hy.le A i))

end
end Flagship.Containers.Routing.Fibers
