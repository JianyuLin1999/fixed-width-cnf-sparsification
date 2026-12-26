import SplitFiveStar

/-!
# Two large directed differences force a pair row

The argument works on an arbitrary ground set. Each directed difference
lies within the part of the label outside the common core.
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

theorem Family.overlap_row (h : Family W w f T) (ht : left W w f T J < 3)
    (hi : i ∈ J) (hj : j ∈ J) (hk : k ∈ J) (hjk : j ≠ k)
    (hu : left W w f T J < mass w (f i \ f j) + mass w (f i \ f k)) :
    RowAt f J {j,k} := by
  have hn : ¬ Disjoint (f i \ f j) (f i \ f k) := by
    intro hd
    have he : mass w (f i \ f j) + mass w (f i \ f k) ≤
        mass w (f i \ core W f J) := by
      unfold mass
      rw [←sum_union hd]
      exact h.mono (union_subset (sdiff_subset_sdiff Subset.rfl (core_in hj))
        (sdiff_subset_sdiff Subset.rfl (core_in hk)))
    have ha : mass w (f i \ core W f J) + mass w (core W f J) = mass w (f i) :=
      sum_sdiff (core_in hi)
    unfold left at hu
    linarith only [hu,he,ha,h.weight i]
  obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp hn
  exact h.pair_presence ht hi hj hk hjk (mem_sdiff.mp hv).1
    (mem_sdiff.mp hv).2 (mem_sdiff.mp hv').2

theorem Family.two_at_two (h : Family W w f T) (hs : Separated w f J)
    (hu : left W w f T J ≤ 2) : J.card ≤ 2 := by
  by_contra! hc
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1 < J.card by omega)
  have hn : (J \ {i,j}).Nonempty := by
    rw [←card_pos,card_sdiff_of_subset (insert_subset hi (singleton_subset_iff.mpr hj)),
      card_pair hij]
    omega
  obtain ⟨k,hk⟩ := hn
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hk
  have hp := h.overlap_row (by linarith) hk.1 hi hj hij
    (by linarith only [hu,hs k hk.1 i hi hk.2.1,hs k hk.1 j hj hk.2.2])
  linarith only [hu,h.pair_difference hp,hs i hi j hj hij]

theorem Family.three_below_twice (h : Family W w f T)
    (ht : left W w f T J < 3) (hu : left W w f T J < 2*x)
    (hs : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → x ≤ mass w (f i \ f j)) : J.card ≤ 3 := by
  by_contra! hc
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1 < J.card by omega)
  obtain ⟨k,hk,l,hl,hki,hkj,hli,hlj,hkl⟩ := pair_fresh hi hj hij hc
  have hp := h.overlap_row ht hk hi hj hij
    (by linarith only [hu,hs k hk i hi hki,hs k hk j hj hkj])
  have hq := h.overlap_row ht hj hi hk hki.symm
    (by linarith only [hu,hs j hj i hi hij.symm,hs j hj k hk hkj.symm])
  have hr := h.overlap_row ht hj hi hl hli.symm
    (by linarith only [hu,hs j hj i hi hij.symm,hs j hj l hl hlj.symm])
  exact ht.not_ge (h.star_bound hp hq hr hij hki.symm hli.symm hkj.symm hlj.symm hkl)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
