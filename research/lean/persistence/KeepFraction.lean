import KeepAlternatives

/-!
# A local upper bound with its exact equality condition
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

def fraction (H : Graph V) (Y : Finset V) (u : V) (R : Finset V) :=
  (∑ P ∈ R.powersetCard 2, if allows H Y u P then (1:ℝ) else 0) / (R.card.choose 2 : ℝ)

theorem fraction_nn (H : Graph V) (Y : Finset V) (u : V) (R : Finset V) :
    0 ≤ fraction H Y u R :=
  div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)

theorem full_fraction (ha : allows H Y u R) (hc : 2 ≤ R.card) : fraction H Y u R = 1 := by
  have hh : (0:ℝ) < R.card.choose 2 := by exact_mod_cast Nat.choose_pos hc
  rw [fraction]
  have he : (∑ P ∈ R.powersetCard 2, if allows H Y u P then (1:ℝ) else 0) =
      ∑ _P ∈ R.powersetCard 2, (1:ℝ) :=
    sum_congr rfl fun _ hp => if_pos (allows_sub ha (mem_powersetCard.mp hp).1)
  rw [he,sum_const,card_powersetCard,nsmul_eq_mul,mul_one,div_self hh.ne']

theorem local_order (H : Graph V) (Y : Finset V) (u : V) (R : Finset V) :
    (if 2 ≤ R.card ∧ allows H Y u R then (1:ℝ) else 0) ≤ fraction H Y u R := by
  split
  next h => exact (full_fraction h.2 h.1).ge
  exact fraction_nn ..

def pairAt (H : Graph V) (W Y : Finset V) (q : V → ℝ) (u : V) :=
  ∑ P ∈ (available H W Y u).powersetCard 2,
    product q P * (if allows H Y u P then 1 else 0) * completion q (available H W Y u \ P)

theorem pairAt_eq (H : Graph V) (W Y : Finset V) (q : V → ℝ) (u : V) :
    pairAt H W Y q u =
      ∑ R ∈ (available H W Y u).powerset, product q R * fraction H Y u R :=
  split_pairs _ _ (fun P => if allows H Y u P then 1 else 0)

theorem at_le (H : Graph V) (W Y : Finset V) (hq : ∀ v, 0 ≤ q v) (u : V) :
    sumAt H W Y q u ≤ pairAt H W Y q u := by
  rw [pairAt_eq]
  exact sum_le_sum fun R _ =>
    mul_le_mul_of_nonneg_left (local_order ..) (Rounding.product_nn hq R)

end
end Flagship.Containers.Routing.Persistence
