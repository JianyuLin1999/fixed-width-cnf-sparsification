import SplitQuarterFour

/-!
# No five separated labels at cost eleven quarters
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

theorem Family.five_charge (h : Family W w f T) (g : OnGrid w 4)
    (hs : Separated w f J) (hu : left W w f T J ≤ 2+3/4)
    (hp : RowAt f J {i,j})
    (hi : i ∈ J) (hj : j ∈ J) (hk : k ∈ J) (hl : l ∈ J) (ho : o ∈ J)
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j)
    (hoi : o ≠ i) (hoj : o ≠ j) (hkl : k ≠ l) (hko : k ≠ o) (hlo : l ≠ o) :
    1/2 ≤ mass w ((f i \ f j) \ f k) := by
  have ht : left W w f T J < 3 := by linarith
  have hr := h.pair_across g hs ht hp hij hl ho hlo
    (by simp [hli,hlj]) (by simp [hoi,hoj])
  have he := h.pair_common g hs ht hr hlo hi hj hk hij hki.symm hkj.symm
    (by simp [hlj.symm,hoj.symm]) (by simp [hkl,hko])
  linarith

theorem Family.quarter_five (h : Family W w f T) (g : OnGrid w 4)
    (hs : Separated w f J) (hu : left W w f T J ≤ 2+3/4) : J.card ≤ 4 := by
  by_contra! hc
  have ht : left W w f T J < 3 := by linarith
  obtain ⟨i,hi,j,hj,hij,hp⟩ := h.some_pair ht (by omega)
  obtain ⟨k,hk,l,hl,hki,hkj,hli,hlj,hkl⟩ := pair_fresh hi hj hij (by omega)
  obtain ⟨o,ho,hoi,hoj,hok,hol⟩ := pair_fifth i j k l hc
  have ha := h.five_charge g hs hu hp hi hj hk hl ho hij hki hkj hli hlj hoi hoj
    hkl hok.symm hol.symm
  have hb := h.five_charge g hs hu hp hi hj hl hk ho hij hli hlj hki hkj hoi hoj
    hkl.symm hol.symm hok.symm
  have hd := h.five_charge g hs hu hp hi hj ho hk hl hij hoi hoj hki hkj hli hlj
    hok hol hkl
  have hkl' := h.pair_disjoint ht hi hj hk hl hkj.symm hlj hkl.symm
  have hko' := h.pair_disjoint ht hi hj hk ho hkj.symm hoj hok
  have hlo' := h.pair_disjoint ht hi hj hl ho hlj.symm hoj hol
  have he : mass w ((f i \ f j) \ f k) + mass w ((f i \ f j) \ f l) +
      mass w ((f i \ f j) \ f o) ≤ mass w (f i \ f j) := by
    unfold mass
    rw [←sum_union hkl', ←sum_union (disjoint_union_left.mpr ⟨hko',hlo'⟩)]
    exact h.mono (union_subset (union_subset sdiff_subset sdiff_subset) sdiff_subset)
  have hm := h.cover hp (b:=2) fun R hr _ => by
    exact_mod_cast h.grid_two (J:=R) (by linarith [h.price_drop hr])
  rw [card_pair hij,Nat.cast_ofNat] at hm
  have hn : (5:ℝ) ≤ J.card := by exact_mod_cast hc
  have hx := left_drop (T:=T) (w:=w) (W:=W) hp le_rfl
  have hy := h.directed_left (by simp : i ∈ ({i,j} : Finset I))
    (by simp : j ∈ ({i,j} : Finset I))
  linarith

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
