import SplitQuarterFive

/-!
# Integer and quarter caps for proper subfamilies
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T : ℝ}
variable {m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j k l o : I}

theorem OnGrid.quarter_cases (g : OnGrid w 4) (S : Finset V)
    (h : 1 ≤ mass w S) : mass w S = 1 ∨ mass w S = 5/4 ∨ mass w S = 3/2 ∨
      mass w S = 7/4 ∨ mass w S = 2 ∨ 9/4 ≤ mass w S := by
  obtain ⟨n,hn⟩ := g.total S
  norm_num at hn
  have hh : 4 ≤ n := by exact_mod_cast (show (4:ℝ) ≤ n by linarith)
  by_cases hl : 9 ≤ n
  · have he : (9:ℝ) ≤ n := by exact_mod_cast hl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith)))))
  have hx : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases hx with rfl|rfl|rfl|rfl|rfl <;> norm_num at hn
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (Or.inl (by linarith)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))

theorem Family.quarter_three (h : Family W w f T) (g : OnGrid w 4)
    (hs : Separated w f J) (hu : left W w f T J ≤ 2) : J.card ≤ 2 := by
  by_contra! hc
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1 < J.card by omega)
  have hn : (J \ {i,j}).Nonempty := by
    rw [←card_pos,card_sdiff_of_subset (insert_subset hi (singleton_subset_iff.mpr hj)),
      card_pair hij]
    omega
  obtain ⟨k,hk⟩ := hn
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hk
  have hd : Disjoint (f i \ f j) (f i \ f k) := by
    refine disjoint_left.mpr fun v hx hy => ?_
    have hp := h.pair_presence (by linarith) hi hj hk.1 (Ne.symm hk.2.2)
      (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2
    linarith [h.gain hp,h.pair_cap g hs hj hk.1 (Ne.symm hk.2.2)]
  have he : mass w (f i \ f j) + mass w (f i \ f k) ≤
      mass w (f i \ core W f J) := by
    unfold mass
    rw [←sum_union hd]
    apply h.mono
    exact union_subset (sdiff_subset_sdiff Subset.rfl (core_in hj))
      (sdiff_subset_sdiff Subset.rfl (core_in hk.1))
  have ha : mass w (f i \ core W f J) + mass w (core W f J) = mass w (f i) :=
    sum_sdiff (core_in hi)
  unfold left at hu
  linarith [h.weight i,g.separator hs hi hj hij,g.separator hs hi hk.1 (Ne.symm hk.2.1)]

def Level (W : Finset V) (w : V → ℝ) (f : I → Finset V) (T : ℝ) (J : Finset I)
    (m : ℕ) (s C : ℝ) : Prop :=
  left W w f T J ≤ m+s → (J.card:ℝ) ≤ (2:ℝ)^m * C

structure QuarterPrior (W : Finset V) (w : V → ℝ) (f : I → Finset V)
    (T : ℝ) (J : Finset I) : Prop where
  int : ∀ R, R ⊂ J → ∀ m, 1 ≤ m → Level W w f T R m 0 (11/16)
  low : ∀ R, R ⊂ J → ∀ m, 2 ≤ m → Level W w f T R m (1/4) (3/4)
  high : Prior W w f T J (3/4) 1

theorem Family.quarter_far (h : Family W w f T) (p : Match f J P Q)
    (hy : extra W w f J P ≤ extra W w f J Q) (hx : 3 ≤ extra W w f J P)
    (hu : left W w f T J ≤ m+1/4) :
    (J.card:ℝ) ≤ (2:ℝ)^m * (11/16) := by
  refine (h.product p hy).trans ((tangent (by norm_num) hx).trans ?_)
  have he : (2:ℝ)^(left W w f T J - 3) ≤ (2:ℝ)^((m:ℝ)+1/4-3) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2) ((m:ℝ)+1/4) 3,
    Real.rpow_add (by norm_num : (0:ℝ) < 2) (m:ℝ) (1/4),Real.rpow_natCast,
    show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at he
  norm_num at he
  have hl := chord (show (0:ℝ) ≤ 1/4 by norm_num) (by norm_num)
  linarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (2:ℝ)^m),
    show (0:ℝ) ≤ (2:ℝ)^m by positivity]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
