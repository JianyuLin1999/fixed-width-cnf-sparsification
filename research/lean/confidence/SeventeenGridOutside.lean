import SeventeenSupport

/-!
# Eleven external labels and a six-element row missing a prescribed label
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W U X Y : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J Q P A B : Finset I} {i j k : I}

namespace GridPair
variable {β : ℝ}

theorem low_label (h : Family W w f T) (hn : J.card = 17)
    (hu : ∀ R, RowAt f J R → R.card ≤ 6) (hq : RowAt f J Q) (he : Q.card = 6)
    (hx : extra W w f J Q < 2) :
    ∃ k ∈ J \ Q, mass w (pool W f J Q \ f k) < 7/6 := by
  have hl : (J \ Q).card = 11 := by rw [card_sdiff_of_subset hq.sub.1]; omega
  apply exists_lt_of_sum_lt
  rw [sum_const,nsmul_eq_mul,hl,incidences (show J \ Q ⊆ J from sdiff_subset)]
  refine lt_of_le_of_lt (b:=mass w (pool W f J Q) * 6) ?_ ?_
  · rw [mass,sum_mul]
    refine sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (h.pos v)
    exact_mod_cast (card_le_card inter_subset_right).trans (hu _ (hq.neighbor hv).1)
  · change extra W w f J Q * 6 < _
    push_cast
    linarith only [hx]

theorem opposite_six (h : Family W w f T) (hn : J.card = 17)
    (hu : ∀ R, RowAt f J R → R.card ≤ 6) (hq : RowAt f J Q) (he : Q.card = 6)
    (hx : extra W w f J Q < 2) (hk : k ∈ J \ Q) :
    ∃ P, RowAt f J P ∧ Disjoint P Q ∧ P.card = 6 ∧ k ∉ P := by
  by_contra ht
  have hl : (J \ Q).card = 11 := by rw [card_sdiff_of_subset hq.sub.1]; omega
  have hh := h.row_test hq ((erase_subset k (J \ Q)).trans sdiff_subset)
    (disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (mem_of_mem_erase hj)).2 hi) (k:=5) (by
      intro R hr hd
      have hs : (J \ Q).erase k ∩ R ⊆ R := inter_subset_right
      by_contra! hb
      have := hu R hr
      have := card_le_card hs
      have h₄ := eq_of_subset_of_card_le hs (by omega)
      exact ht ⟨R,hr,hd.symm,by omega,fun h => (mem_erase.mp (mem_inter.mp (h₄.symm ▸ h)).1).1 rfl⟩)
  rw [card_erase_of_mem hk,hl] at hh
  norm_num at hh
  linarith only [hh,hx]

/-- At least half a unit of mass must be omitted throughout Q. -/
theorem full_mass (h : Family W w f T) (hu : ∀ R, RowAt f J R → R.card ≤ 6)
    (hq : RowAt f J Q) (he : Q.card = 6) (hs : ∀ S, RowAt f Q S → S.card ≤ 2)
    (hp : RowAt f J P) (hd : Disjoint P Q) (hx : extra W w f J P < 2) :
    1/2 < mass w (bloc W f J Q) := by
  let U := pool W f J P
  let B := U.filter fun v => omissions f J v = Q
  have hb : B ⊆ bloc W f J Q := fun v hv =>
    mem_filter.mpr ⟨(mem_core.mp (mem_sdiff.mp (mem_filter.mp hv).1).1).1,(mem_filter.mp hv).2⟩
  have hm : (Q.card:ℝ) ≤ 2 * mass w U + 4 * mass w B := by
    refine (h.count hp hq.sub.1 hd).trans ?_
    unfold B
    rw [mass,mass,sum_filter,mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun v hv => ?_
    have hr := (hp.neighbor hv).1
    split
    next heq =>
      rw [heq,inter_self,he]
      push_cast
      linarith
    next hn =>
      have ht : (Q ∩ omissions f J v).card ≤ 2 := by
        by_contra! ha
        have hh : (Q ∩ omissions f J v).card < Q.card := by
          have h₁ := hu _ hr
          have h₂ := card_le_card (show Q ∩ omissions f J v ⊆ Q from inter_subset_left)
          by_contra! hnot
          have hb := eq_of_subset_of_card_le (show Q ∩ omissions f J v ⊆ Q from
            inter_subset_left) hnot
          apply hn
          exact (eq_of_subset_of_card_le (show Q ∩ omissions f J v ⊆ omissions f J v from
            inter_subset_right) (by omega)).symm.trans hb
        exact ha.not_ge (hs _ (hr.tri_trace hq.sub.1 (by omega) hh))
      rw [mul_comm (2:ℝ),mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (h.pos v)
  rw [he] at hm
  push_cast at hm
  change mass w U < 2 at hx
  linarith only [hm,hx,h.mono hb]

end GridPair

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
