import SeventeenEightSeparate

/-!
# Donors inside the square spanned by a diagonal
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {i j : I} {k : ℕ}
variable {K D : Finset (Finset I)} {l p q r : I} {u₀ : V}

theorem OctAxes.reserve_count (d : OctAxes f Q K) (a : Octet W w f T Q)
    (hr : RowAt f Q R) (hp : P ⊆ Q) (hd : Disjoint R P)
    (ht : ∀ S, RowAt f Q S → Disjoint R S → (P ∩ S).card * k ≤ octLoss K S) :
    (P.card : ℝ) * k < 4 := by
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (a.fam.count hr hp hd) (Nat.cast_nonneg k)) ?_
  rw [sum_mul]
  refine lt_of_le_of_lt (le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (s:=pool W f Q R) (t:=living W f Q) ?_ ?_)) (a.reserve d)
  · refine sum_le_sum fun v hv => ?_
    rw [mul_assoc,←Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (ht _ (hr.neighbor hv).1 (hr.neighbor hv).2)) (a.fam.pos v)
  · exact fun v hv => mem_filter.mpr ⟨(mem_core.mp (mem_sdiff.mp hv).1).1,(hr.neighbor hv).1⟩
  · exact fun v _ _ => mul_nonneg (a.fam.pos v) (Nat.cast_nonneg _)

theorem OctAxes.loss_small (c : CubeSix Q K) (hr : RowAt f Q R)
    (ht : R.card ≤ 2) : 2 ≤ octLoss K R := by
  have h := c.avoid (E:=octMiss K R) (filter_subset _ _) hr.sub.1 hr.ne
    (fun _ h => (mem_filter.mp h).2)
  unfold octLoss
  by_cases hh : R.card ≤ 1
  · have := Nat.mul_le_mul h.1 hh
    omega
  have hu : (octMiss K R).card ≤ 2 := by
    by_contra! h'
    rw [show (octMiss K R).card = 3 by omega] at h
    norm_num at h
    omega
  have := Nat.mul_le_mul hu ht
  omega

theorem OctAxes.diagonal (d : OctAxes f Q K) (a : Octet W w f T Q)
    (hr : RowAt f Q R) (he : octMiss K R = {P})
    (hs : RowAt f Q S) (hd : Disjoint R S) (ht : S.card = 2)
    (hi : S ⊆ Q \ P) : (octMiss K S).card ≤ 1 := by
  have hp : P ∈ K := (mem_filter.mp (show P ∈ octMiss K R by rw [he]; simp)).1
  have hc := d.half _ (d.opp P hp)
  have hu : R ⊆ Q \ P := by
    have hd : Disjoint P R := (mem_filter.mp (show P ∈ octMiss K R by rw [he]; simp)).2
    exact fun _ h => mem_sdiff.mpr ⟨hr.sub.1 h,fun h' => disjoint_left.mp hd h' h⟩
  by_contra! hn
  obtain ⟨B,hb,hb'⟩ := exists_mem_ne hn P
  obtain ⟨hb,hb₀⟩ := mem_filter.mp hb
  have hb₁ := d.opp _ hb
  have hb₂ := d.half _ hb₁
  have ht' : S ⊆ Q \ B := fun _ h => mem_sdiff.mpr
    ⟨hs.sub.1 h,fun h' => disjoint_left.mp hb₀ h' h⟩
  have hh : Q \ P ≠ Q \ B := by
    intro h
    apply hb'
    rw [← Finset.sdiff_sdiff_eq_self (d.half _ hb).1.sub.1,←h,
      Finset.sdiff_sdiff_eq_self (d.half _ hp).1.sub.1]
  have hm := a.two_inter hc.1 hc.2 hb₂.1 hh
  have hq := eq_of_subset_of_card_le (subset_inter hi ht') (hm.trans_eq ht.symm)
  have hx : Q \ B ∈ octMiss K R := by
    refine mem_filter.mpr ⟨hb₁,disjoint_left.mpr fun i hi' h => ?_⟩
    have hiS : i ∈ S := hq.symm ▸ mem_inter.mpr ⟨hu h,hi'⟩
    exact disjoint_left.mp hd h hiS
  rw [he,mem_singleton] at hx
  obtain ⟨i,hi'⟩ := hs.ne
  exact (mem_sdiff.mp (hi hi')).2 (hx ▸ ht' hi')

theorem OctAxes.two_missing (d : OctAxes f Q K) (a : Octet W w f T Q)
    (c : CubeSix Q K) (hr : RowAt f Q R) (ht : R.card ≤ 2) : 2 ≤ (octMiss K R).card := by
  by_contra! hn
  by_cases h : octMiss K R = ∅
  · have hu := d.reserve_count a hr (P:=Q \ R) (k:=1) sdiff_subset
      disjoint_sdiff_self_right (by
        intro S hs hd
        have he : S.card ≠ 4 := fun he => notMem_empty S
          (h ▸ (show S ∈ octMiss K R from mem_filter.mpr ⟨d.four a hs he,hd.symm⟩))
        have h₂ : S.card ≤ 2 := by
          have := a.no_three hs
          have := a.small _ hs
          omega
        rw [mul_one]
        exact le_trans (card_le_card inter_subset_right) (h₂.trans (loss_small c hs h₂)))
    rw [card_sdiff_of_subset hr.sub.1,a.size] at hu
    have h₁ : (6:ℝ) ≤ ↑(8 - R.card) := by exact_mod_cast (show 6 ≤ 8 - R.card by omega)
    push_cast at hu
    linarith only [hu,h₁]
  obtain ⟨P,hp⟩ := card_eq_one.mp (show (octMiss K R).card = 1 by
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
    omega)
  obtain ⟨hp₀,hp₁⟩ := mem_filter.mp (show P ∈ octMiss K R by rw [hp]; simp)
  have hs : R ⊆ Q \ P := fun _ h => mem_sdiff.mpr
    ⟨hr.sub.1 h,fun h' => disjoint_left.mp hp₁ h' h⟩
  have hu := d.reserve_count a hr (P:=(Q \ P) \ R) (k:=2) (sdiff_subset.trans sdiff_subset)
      disjoint_sdiff_self_right (by
    intro S hs' hd
    by_cases he : S.card = 4
    · have he' : S ∈ octMiss K R := mem_filter.mpr ⟨d.four a hs' he,hd.symm⟩
      rw [hp,mem_singleton] at he'
      have hh : Disjoint ((Q \ P) \ R) S := by
        subst S
        exact disjoint_sdiff_self_right.symm.mono_left sdiff_subset
      rw [disjoint_iff_inter_eq_empty.mp hh,card_empty,zero_mul]
      exact Nat.zero_le _
    have h₂ : S.card ≤ 2 := by
      have := a.no_three hs'
      have := a.small _ hs'
      omega
    have hh := (card_le_card (inter_subset_right (s₁:=(Q \ P) \ R))).trans h₂
    by_cases hy : (((Q \ P) \ R) ∩ S).card ≤ 1
    · exact le_trans (Nat.mul_le_mul_right 2 hy) (loss_small c hs' h₂)
    have hx := eq_of_subset_of_card_le (inter_subset_right (s₁:=(Q \ P) \ R) (s₂:=S))
      (by omega)
    have hz := d.diagonal a hr hp hs' hd (by rw [←hx];omega)
      (by rw [←hx]; exact inter_subset_left.trans sdiff_subset)
    have := Nat.mul_le_mul hz h₂
    unfold octLoss
    omega)
  rw [card_sdiff_of_subset hs,card_sdiff_of_subset (d.half P hp₀).1.sub.1,a.size,
    (d.half P hp₀).2] at hu
  have h₁ : (2:ℝ) ≤ ↑(8 - 4 - R.card) := by exact_mod_cast (show 2 ≤ 8 - 4 - R.card by omega)
  push_cast at hu
  linarith only [hu,h₁]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
