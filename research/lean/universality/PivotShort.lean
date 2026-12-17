import PivotPairs

/-!
# Charges for the distance constraints on a small set
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

variable {z₀ t₀ : Fin m} {I I' : Finset (Ticket n m)} {L : Finset (Host n)}


theorem pair_sub (he : E ∈ powersetCard 2 T) : ({E} : Host n) ⊆ pairs n :=
  singleton_subset_iff.mpr (mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp he).2⟩)

def breadth (Δ D : ℕ) : ℝ := (scale (radius Δ D))^2

theorem short_dom (z : Fin m) (v : Fin n) (hm : 0 < m) (hj : J ⊆ pairs m)
    (hd : Deg J Δ) (ht : (T.card:ℝ) * breadth Δ D ≤ m / 32) :
    bill (atDom v) (short z J D T) ≤ 1/32 := by
  let A := fun E => block z (near J D) ({E} : Host n)
  have hb (E) (he : E ∈ powersetCard 2 T) :
      bill (atDom v) (A E) ≤ if v ∈ E then tariff m (radius Δ D) 1 2 else 0 := by
    simpa [vertices,A,(mem_powersetCard.mp he).2] using
      (singleton_parts E).dom z v (pair_sub he) (show near J D ⊆ pairs m from filter_subset ..)
        (near_deg hj hd D)
  refine ((bill_over _ _ A).trans (sum_le_sum hb)).trans ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  have h₀ : 0 < (m:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ h₀
  rw [mul_left_comm, pair_price hm,mul_one_div]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (pair_star T v)) (sq_nonneg _)).trans ht

theorem short_ran (z a : Fin m) (hm : 0 < m) (hj : J ⊆ pairs m)
    (hd : Deg J Δ) (hs : T.card ≤ m) (ht : (T.card:ℝ) * breadth Δ D ≤ m / 32) :
    bill (atRan a) (short z J D T) ≤ 1/16 := by
  let A := fun E => block z (near J D) ({E} : Host n)
  have hb (E) (he : E ∈ powersetCard 2 T) :
      (m:ℝ) * bill (atRan a) (A E) ≤ 2 * tariff m (radius Δ D) 1 2 := by
    simpa [vertices,A,(mem_powersetCard.mp he).2] using
      (singleton_parts E).ran z a (pair_sub he) (show near J D ⊆ pairs m from filter_subset ..)
        (near_deg hj hd D)
  have h₀ : 0 < (m:ℝ) := by positivity
  refine (bill_over _ _ A).trans ?_
  apply le_of_mul_le_mul_left _ h₀
  rw [Finset.mul_sum]
  refine (sum_le_sum hb).trans ?_
  rw [sum_const,nsmul_eq_mul,card_powersetCard]
  have hh : (T.card.choose 2:ℝ) ≤ T.card * (m:ℝ) := by
    exact_mod_cast (Nat.choose_le_pow _ 2).trans (by rw [sq];exact Nat.mul_le_mul_left _ hs)
  have h' := scale_pos (radius Δ D)
  refine (mul_le_mul_of_nonneg_right hh (by unfold tariff;positivity)).trans ?_
  rw [show (T.card:ℝ) * m * (2 * tariff m (radius Δ D) 1 2) =
      2 * (T.card * (m * tariff m (radius Δ D) 1 2)) by ring,pair_price hm]
  unfold breadth at ht
  linarith

end
end Flagship.Containers.Routing.Universality.Pivot
