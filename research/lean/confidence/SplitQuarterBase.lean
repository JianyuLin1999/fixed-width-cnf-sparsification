import SplitQuarterOverlap

/-!
# Selecting one pair when the cost is below three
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

theorem Family.some_pair (h : Family W w f T) (hu : left W w f T J < 3)
    (hc : 4 ≤ J.card) : ∃ i ∈ J, ∃ j ∈ J, i ≠ j ∧ RowAt f J {i,j} := by
  have aux {P : Finset I} (hp : RowAt f J P) (h₁ : 1 < P.card) :
      ∃ i ∈ J, ∃ j ∈ J, i ≠ j ∧ RowAt f J {i,j} := by
    obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp h₁
    have he : ({i,j} : Finset I) = P := by
      apply eq_of_subset_of_card_le (insert_subset hi (singleton_subset_iff.mpr hj))
      rw [card_pair hne]
      exact h.grid_two (by linarith [h.price_drop hp])
    exact ⟨i,hp.sub.1 hi,j,hp.sub.1 hj,hne,he.symm ▸ hp⟩
  obtain ⟨P,Q,p,_⟩ := h.oriented (show 1 < J.card by omega)
  by_cases hp : 1 < P.card
  · exact aux p.first hp
  by_cases hq : 1 < Q.card
  · exact aux p.second hq
  have ha : (P.card:ℝ) ≤ 1 := by exact_mod_cast le_of_not_gt hp
  have hb : (Q.card:ℝ) ≤ 1 := by exact_mod_cast le_of_not_gt hq
  have hn : (4:ℝ) ≤ J.card := by exact_mod_cast hc
  have he := left_drop (T:=T) (w:=w) (W:=W) p.first le_rfl
  linarith [h.sides p,h.remaining p.first.ne,mul_le_mul_of_nonneg_left hb
    (zero_le_one.trans (h.gain p.first))]

theorem Family.pair_difference (h : Family W w f T)
    (hp : RowAt f J {i,j}) : mass w (f i \ f j) ≤ left W w f T J - 1 := by
  refine (h.directed_left (by simp : i ∈ ({i,j} : Finset I))
    (by simp : j ∈ ({i,j} : Finset I))).trans (h.price_drop hp)

theorem pair_fresh (hi : i ∈ J) (hj : j ∈ J) (hne : i ≠ j)
    (hc : 4 ≤ J.card) :
    ∃ k ∈ J, ∃ l ∈ J, k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ k ≠ l := by
  have hh : 1 < (J \ {i,j}).card := by
    rw [card_sdiff_of_subset (insert_subset hi (singleton_subset_iff.mpr hj)),card_pair hne]
    omega
  obtain ⟨k,hk,l,hl,hkl⟩ := one_lt_card.mp hh
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hk hl
  exact ⟨k,hk.1,l,hl.1,hk.2.1,hk.2.2,hl.2.1,hl.2.2,hkl⟩

theorem pair_fifth (i j k l : I)
    (hc : 5 ≤ J.card) : ∃ o ∈ J, o ≠ i ∧ o ≠ j ∧ o ≠ k ∧ o ≠ l := by
  by_contra! he
  have hh : J ⊆ {i,j,k,l} := by
    intro o ho
    by_cases hoi : o = i
    · simp [hoi]
    by_cases hoj : o = j
    · simp [hoj]
    by_cases hok : o = k
    · simp [hok]
    simp [he o ho hoi hoj hok]
  have hh' := card_le_card hh
  have ht : ({i,j,k,l} : Finset I).card ≤ 4 := by
    have hu := card_insert_le i ({j,k,l}: Finset I)
    have hv := card_insert_le j ({k,l}: Finset I)
    have hw := card_insert_le k ({l}: Finset I)
    rw [card_singleton] at hw
    omega
  omega

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
