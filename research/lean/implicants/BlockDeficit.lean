import BlockCover

/-!
# The deficit of a cover by one or two choices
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

namespace Stability

def slots (k : ℕ) (E S : Finset V) (D : V → Finset V) :=
  k * S.card + ∑ v ∈ E \ S, (D v).card

def gain (k lost : ℕ) : ℝ := 1 + (lost:ℝ) / (5 * (k:ℝ)^2)

theorem gain_one (k n : ℕ) : 1 ≤ gain k n :=
  le_add_of_nonneg_right (by positivity)

theorem slots_le (hs : S ⊆ E) (hc : E.card ≤ k) {D : V → Finset V}
    (hy : ∀ v ∈ E \ S, (D v).card ≤ k) : slots k E S D ≤ k^2 := by
  apply le_trans (Nat.add_le_add_left (sum_le_sum hy) (k*S.card))
  rw [sum_const,smul_eq_mul,mul_comm _ k,←mul_add,add_comm S.card,
    card_sdiff_add_card_eq_card hs,sq]
  exact Nat.mul_le_mul_left k hc

namespace Family
variable (T : Family V k)

theorem combined (hk : 0 < k) (he : T.required E) (hc : E.card ≤ k)
    (hs : S ⊆ E) {D : V → Finset V}
    (hy : ∀ v ∈ E \ S, ∃ F, T.required F ∧ F.card ≤ k ∧ v ∉ F ∧ D v ⊆ F)
    (h : ∀ R ∈ T.sets, Disjoint S R → ∃ v ∈ E \ S, v ∈ R ∧ ¬Disjoint (D v) R) :
    ((k:ℝ)^2 - slots k E S D) * T.total ≤ 5 * (k:ℝ)^2 * T.gap := by
  have hl := T.paired hk he hc sdiff_subset hy
  have ht : (slots k E S D:ℝ) ≤ (k:ℝ)^2 := by
    have hx : slots k E S D ≤ k^2 := by
      apply slots_le hs hc
      intro v hv
      obtain ⟨_,_,hm,_,hu⟩ := hy _ hv
      exact (card_le_card hu).trans hm
    exact_mod_cast hx
  have hb := mul_le_mul_of_nonneg_right ht T.gap_nn
  unfold slots at hb ⊢
  push_cast at hb ⊢
  apply le_of_mul_le_mul_left _ (show 0 < penalty k by linarith only [penalty_lb hk])
  linarith only [hb,hl,mul_le_mul_of_nonneg_left (T.cover h)
    (mul_nonneg (penalty_nn hk) (sq_nonneg (k:ℝ))),
    mul_le_mul_of_nonneg_left (T.portion hk he hc hs) (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_right (five hk) (mul_nonneg (sq_nonneg (k:ℝ)) T.gap_nn)]

theorem plus (hk : 0 < k) (h : (n:ℝ) * T.total ≤ 5 * (k:ℝ)^2 * T.gap) :
    gain k n * T.total ≤ T.value := by
  rw [gain,add_mul,one_mul,div_mul_eq_mul_div]
  have hh := (div_le_iff₀ (by positivity : (0:ℝ) < 5 * (k:ℝ)^2)).mpr
    (show (n:ℝ) * T.total ≤ T.gap * (5*(k:ℝ)^2) by linarith only [h])
  unfold gap at hh
  linarith

end Family

end Stability

end
end Flagship.Containers.Routing.Transversal
