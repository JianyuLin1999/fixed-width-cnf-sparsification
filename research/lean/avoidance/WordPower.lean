import WordPay

/-!
# One explicit finite size bound
-/
namespace Flagship.Containers.Routing.Sprinkle.Words
open Finset Function Filter Fragments
open scoped Classical Topology
noncomputable section
variable {ι J V : Type} [Fintype ι] [Fintype J] [Fintype V]
variable {r m k n : ℕ} {t s p c q δ a b ε : ℝ}

theorem square_two (hm : 12 ≤ m) : 4*m^2 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ i hi ih =>
    rw [pow_succ 2 i]
    nlinarith

theorem square_d (hm : 12 ≤ m) (hd : 2 ≤ k) : k^2*m^2 ≤ k^m := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le ((by decide : 2 ≤ 12).trans hm)
  have hu := square_two hm
  rw [pow_add] at hu ⊢
  exact Nat.mul_le_mul_left _ (le_trans (show (2+l)^2 ≤ 2^l by norm_num at hu; omega)
    (Nat.pow_le_pow_left hd _))

theorem ready_size [Nontrivial J] (hm : 12 ≤ Fintype.card ι) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hm' : 32 ≤ t * Fintype.card ι) : Ready ι J t := by
  have hd : 2 ≤ Fintype.card J := Fintype.one_lt_card
  have hi : 0 < Fintype.card ι := by omega
  have hn : (Fintype.card J:ℝ)^2 * (Fintype.card ι:ℝ)^2 ≤ Fintype.card (ι → J) := by
    rw [Fintype.card_fun]
    exact_mod_cast square_d hm hd
  apply ready (by omega) ht ht'
  rw [size,div_mul_eq_mul_div,le_div_iff₀ (by positivity),Fintype.card_prod,Nat.cast_mul]
  have he := mul_le_mul_of_nonneg_right hm'
    (show 0 ≤ (Fintype.card ι:ℝ)*(Fintype.card J:ℝ)^2 by positivity)
  linarith [mul_le_mul_of_nonneg_right hn ht]

def scale (k : ℕ) (s c q ε : ℝ) : ℝ :=
  12 + 32/s + 4/c^k + (k:ℝ)^2 / (min (s*ε^2/8) (q*ε) * (c^k/4)^2)

theorem scales (hs : 0 < s) (hc : 0 < c) (hq : 0 < q) (he : 0 < ε)
    (hm : scale k s c q ε ≤ (m:ℝ)) :
    12 ≤ m ∧ 32 ≤ s*m ∧ 1 ≤ c^k/4*m ∧
    (k:ℝ)^2 ≤ min (s*ε^2/8) (q*ε)*(c^k/4)^2*m := by
  unfold scale at hm
  let a := min (s*ε^2/8) (q*ε)*(c^k/4)^2
  have hp : 0 < a := by unfold a; positivity
  change 12 + 32/s + 4/c^k + (k:ℝ)^2/a ≤ _ at hm
  have ht : 0 ≤ (k:ℝ)^2/a := by positivity
  have hu : 0 ≤ 4/c^k := by positivity
  have hv : 0 ≤ 32/s := by positivity
  refine ⟨?_,?_,?_,?_⟩
  · exact_mod_cast show (12:ℝ) ≤ m by linarith
  · linarith [(div_le_iff₀ hs).mp (show 32/s ≤ m by linarith)]
  · linarith [(div_le_iff₀ (pow_pos hc k)).mp (show 4/c^k ≤ m by linarith)]
  · rw [mul_comm _ (m:ℝ)]
    exact (div_le_iff₀ hp).mp (by linarith)

end
end Flagship.Containers.Routing.Sprinkle.Words
