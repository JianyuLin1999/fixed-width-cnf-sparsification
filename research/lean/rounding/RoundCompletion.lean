import RoundBilling
import RoundSum

/-!
# Rewriting the expected cost using completed samples
-/
namespace Flagship.Containers.Routing.Rounding
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {q p : V → ℝ} {b : Finset V → ℝ} {f : V → V}

def costBack (A : Graph V) (b : Finset V → ℝ) (k : ℕ) (W Y : Finset V) :=
  ∑ T ∈ back A b W Y, (k:ℝ)^T.card * fee k T.card

theorem rewritten (hk : 0 < k) (hq : ∀ v, 0 ≤ q v) (A : Graph V)
    (b : Finset V → ℝ) (W : Finset V) :
    mean W (draw q k) (toll A b q k W) = mean W (draw q k) (costBack A b k W) := by
  have h : ∀ X, demands A b W X ⊆ W.powerset :=
    fun _ _ ht => mem_powerset.mpr (keeper ht).1
  have h' : ∀ Y, back A b W Y ⊆ W.powerset := fun _ => filter_subset _ _
  unfold toll costBack
  rw [opposite W _ h,opposite W _ h']
  exact sum_congr rfl fun T _ => transport hk hq A b W T (fee k T.card)

theorem charge_size [Fintype V] (hk : 0 < k) (hn : 0 < n) (hb : ∀ S ∈ A, 0 ≤ b S)
    (hs : ∀ S ∈ A, S.card ≤ k) (W Y : Finset V) :
    ∑ T ∈ back A b W Y with T.card = n, (k:ℝ)^T.card * fee k T.card ≤
      (1/2:ℝ)^n * ∑ S ∈ within A Y, b S := by
  let C := (back A b W Y).filter fun T => T.card = n
  have hc : ∀ T ∈ C, T.card = n := fun _ h => (mem_filter.mp h).2
  have ht : ∀ T ∈ C, Critical (within A Y) b T := by
    intro T h
    obtain ⟨_,hy,hm⟩ := mem_filter.mp (mem_filter.mp h).1
    exact critical_of_minimal hy hm
  have hw : ∀ S ∈ within A Y, 0 ≤ b S := fun S h => hb S (mem_filter.mp h).1
  have h := count hk hn hw (fun S h => hs S (mem_filter.mp h).1) ht hc
  have he : ∑ T ∈ C, (k:ℝ)^T.card * fee k T.card = C.card * ((k:ℝ)^n * fee k n) := by
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_congr rfl fun T h => by rw [hc T h]
  rw [he]
  refine (mul_le_mul_of_nonneg_right h (by unfold fee; positivity)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (saved hk hn le_rfl) (sum_nonneg hw)

end
end Flagship.Containers.Routing.Rounding
