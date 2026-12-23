import DegreeFanReach
import DegreeFanLaw

/-!
# Connected examples with exact unit price and an arbitrarily small probability of a hit
-/
namespace Flagship.Containers.Routing.Degree
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {W T : Finset V}
variable {m k : ℕ} {z : Fin m} {p a : ℝ}

theorem fan_probability (hw : W.Nonempty) (hp : 0 ≤ p) (hu : p < 1)
    (T : Finset V) (z : Fin m) :
    1 - (1-(1-p)^m) ^ W.card - p ^ T.card ≤ coin univ p (okay (fan W T z)) := by
  let a := -Real.log (1-p)
  have ha : 0 ≤ a := neg_nonneg.mpr (Real.log_nonpos
    (sub_nonneg.mpr hu.le) (by linarith))
  have h₁ : chance a = p := by unfold a; rw [chance,neg_neg,Real.exp_log (by linarith),sub_sub_cancel]
  have h₂ : chance (a*m) = 1-(1-p)^m := by
    unfold a; rw [chance,mul_comm,←mul_neg,Real.exp_nat_mul,neg_neg,Real.exp_log (by linarith)]
  simpa only [h₁,h₂] using fan_avoid hw ha T z

/-- A single edge meets an edge through every vertex. All edges have size k. -/
structure SparseExample (H : Graph V) (m k : ℕ) : Prop where
  uniform : ∀ E ∈ H, E.card = k
  few : H.card ≤ Fintype.card V
  reach : ∃ C ∈ H, ∀ y, ∃ E ∈ H, y ∈ E ∧ (E ∩ C).Nonempty
  lower : Heavy (1/m) 1 H
  upper : ∃ G, Covers G H ∧ bill (1/m) G = 1

theorem fan_example (hm : 2 ≤ m) (hk : m < k) {l : ℕ} (hl : 0 < l) :
    ∃ (n : ℕ) (H : Graph (Fin n × Fin m)), SparseExample H m k ∧
    l * m * H.card ≤ (l+1) * Fintype.card (Fin n × Fin m) ∧
    ∀ p : ℝ, 0 ≤ p → p < 1 →
      1 - (1-(1-p)^m) ^ k - p ^ (k-m) ≤ coin univ p (okay H) := by
  let n := l*m^k + k
  obtain ⟨W,_,hw⟩ := exists_subset_card_eq
    (show k ≤ (univ : Finset (Fin n)).card by simp [n])
  obtain ⟨T,hs,ht⟩ := exists_subset_card_eq
    (show k-m ≤ W.card by omega)
  let z : Fin m := ⟨0,by omega⟩
  have hn : T.Nonempty := card_pos.mp (by omega)
  have hn₁ : l*m^W.card ≤ Fintype.card (Fin n) := by simp [hw,n]
  have hn₂ : m^W.card ≤ Fintype.card (Fin n) :=
    (Nat.le_mul_of_pos_left _ hl).trans hn₁
  refine ⟨n,fan W T z,⟨fun _ h => (fan_uniform hs (by omega) z h).trans hw,
    fan_few hm hn₂ T z,fan_reach hs hn (by omega) z,fan_heavy W T z,fan_row hs hn z⟩,fan_sparse hn₁ T z,?_⟩
  intro p hp hu
  simpa only [hw,ht] using fan_probability (W:=W) (card_pos.mp (by omega)) hp hu T z

end
end Flagship.Containers.Routing.Degree
