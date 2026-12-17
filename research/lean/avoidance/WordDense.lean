import WordReady

/-!
# Every large family contains a rare short set
-/
namespace Flagship.Containers.Routing.Sprinkle.Words
open Finset Function Filter Fragments
open scoped Classical Topology
noncomputable section
variable {ι J V : Type} [Fintype ι] [Fintype J] [Fintype V]
variable {r m k n : ℕ} {t s p c q δ a b ε : ℝ}

variable [AddGroup J] [Nontrivial J]

theorem dense_rare (h : Ready ι J t) (hc : 0 < c) (hs : c ≤ 1)
    (hm : 1 ≤ δ * Fintype.card ι) (hd : 4*δ ≤ c^Fintype.card J)
    {A : Finset (ι → J)} (ha : dense A δ) : A ∈ reduced ι J t c := by
  obtain ⟨ha,hk,hl⟩ := ha
  refine in_reduced.mpr ⟨ha,hk,extend h.hm h.hn hk,?_⟩
  have hk' := pow_le_pow_of_le_one hc.le hs hk
  have hu := Z_upper h.ht A
  have hh := Z_lower h.ht h.pair (∅ : Finset (ι → J))
  rw [holes_empty,card_univ] at hh
  have hn : Fintype.card ι ≤ Fintype.card (ι × J) := by
    rw [Fintype.card_prod]
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  have hh' : (holes A).card + (1:ℝ) < c^A.card * Fintype.card (ι × J)/2 := by
    have he := mul_le_mul_of_nonneg_right (hd.trans hk') (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι))
    have hj := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hn) (pow_nonneg hc.le A.card)
    linarith
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hh (pow_nonneg hc.le A.card))
  linarith [h.few,mul_lt_mul_of_pos_right hh' (Real.exp_pos (size ι J * -t))]

theorem legal_size (h : Ready ι J t) (hc : 0 < c) (hs : c ≤ 1)
    (hp : 0 < δ) (hm : 1 ≤ δ * Fintype.card ι) (hd : 4*δ ≤ c^Fintype.card J)
    (he : (Fintype.card J:ℝ)^2 ≤ ε*δ^2*Fintype.card ι)
    {A : Finset (ι → J)} (ha : Legal (reduced ι J t c) A) :
    (A.card:ℝ) ≤ ε * Fintype.card (ι → J) := by
  have hi : 0 < Fintype.card ι := by have := h.hm; omega
  have hh := rainbow (A:=A) hi hp fun B hb hd' => ha _ (dense_rare h hc hs hm hd hd') hb
  have hj := hh.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
  apply le_of_mul_le_mul_right _ (show 0 < δ^2 * (Fintype.card ι:ℝ) by positivity)
  linarith

end
end Flagship.Containers.Routing.Sprinkle.Words
