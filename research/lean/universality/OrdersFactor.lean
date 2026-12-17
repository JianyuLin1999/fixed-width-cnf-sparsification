import OrdersFirst
import LastScale

/-!
# The published input as equality of first times on permutations
-/
namespace Flagship.Containers.Routing.Universality.Pivot.EdgeOrders
open Finset Function Filter OrderLaw
open scoped Classical Topology
noncomputable section
variable {V : Type*} [DecidableEq V] {W A : Finset V} {P : Finset (Finset V)}
variable {n m k i j h Δ : ℕ} {p q ρ ε : ℝ}

def factorTime (Δ : ℕ) (e : Listing (pairs n)) := first e fun G => available G (Δ+1) ∅
def coverTime (Δ : ℕ) (e : Listing (pairs n)) := first e fun G => isolatedCount Δ G = 0

theorem factor_after (e : Listing (pairs n)) (he : factorTime Δ e = coverTime Δ e) :
    ¬Hit.ordinary Δ (chain e) := by
  rintro ⟨G,hG,hc,hn⟩
  obtain ⟨i,hi,rfl⟩ := (belongs_chain e).mp hG
  have ht : coverTime Δ e ≤ i := (first_iff _ _ hi).mpr ⟨i,le_rfl,Nat.eq_zero_of_le_zero hc⟩
  rw [←he] at ht
  obtain ⟨j,hj,M,⟨hr,hp⟩,hz⟩ := (first_iff _ _ hi).mp ht
  exact hn ⟨M,⟨hr,hp.trans (grow e hj)⟩,hz⟩

/-- First times agree with high probability on divisible orders. -/
def FactorInput (Δ : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Δ+1 ∣ n →
    (∑ e : Listing (pairs n), mark (factorTime Δ e ≠ coverTime Δ e)) /
      (pairs n).card.factorial ≤ ε

theorem ordinary (h : FactorInput Δ) : Hit.HKMP Δ := by
  intro ε he
  filter_upwards [h ε he] with n hn
  intro hd
  apply le_trans _ (hn hd)
  rw [Hit.ordinaryRate,average]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro e _
  by_cases ht : factorTime Δ e = coverTime Δ e
  · simp [mark,ht,factor_after e ht]
  simp only [mark,if_pos ht]
  split <;> norm_num

end
end Flagship.Containers.Routing.Universality.Pivot.EdgeOrders
