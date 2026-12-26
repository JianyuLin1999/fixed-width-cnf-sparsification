import SplitWidthMinimal

/-!
# Distinct rows meet on fewer than a quarter of the labels
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T : ℝ}
variable {m n : ℕ} {v₀ : V}
variable {f : I → Finset V} {P Q R J : Finset I} {i j k l o : I}

theorem Failure.trace_quarter (h : Failure W w f T J m)
    (hp : RowAt f J P) (hq : RowAt f J Q) (hne : P ≠ Q) :
    4*((P ∩ Q).card:ℝ) < J.card := by
  rcases (P ∩ Q).eq_empty_or_nonempty with he|he
  · rw [he,card_empty]
    have hh : 0 < J.card := card_pos.mpr (hp.ne.mono hp.sub.1)
    simp [hh]
  have aux {R S : Finset I} (hr : RowAt f J R) (hs : RowAt f J S)
      (ha : ¬ R ⊆ S) (hn : (R ∩ S).Nonempty) :
      left W w f T (R ∩ S) ≤ left W w f T J - 2 := by
    obtain ⟨v,hv⟩ := hs.witness
    have ht : RowAt f R (R ∩ S) := by
      refine ⟨⟨inter_subset_left,fun hh => ha (hh.trans inter_subset_right)⟩,hn,v,?_⟩
      rw [←hv]
      ext i
      simp only [mem_omissions,mem_inter]
      exact ⟨fun hi => ⟨hi.1,hr.sub.1 hi.1,hi.2⟩,fun hi => ⟨hi.1,hi.2.2⟩⟩
    linarith only [h.fam.price_drop ht,h.fam.price_drop hr]
  have ht : left W w f T (P ∩ Q) ≤ left W w f T J - 2 := by
    by_cases ha : P ⊆ Q
    · rw [inter_comm] at he ⊢
      exact aux hq hp (fun hh => hne (Subset.antisymm ha hh)) he
    exact aux hp hq ha he
  have hh := h.prior (by decide : 0 < 2) (inter_subset_left.trans hp.sub.1) he
    (by simpa using ht)
  exact_mod_cast hh

/-- Even the weak threshold `5/12` leaves room for at most one
opposite row. The argument uses the strict quarter bound. -/
theorem Failure.opposite_unique (h : Failure W w f T J m)
    (hp : RowAt f J P) (hq : RowAt f J Q) (hr : RowAt f J R)
    (hd : Disjoint P Q) (he : Disjoint P R) (hP : 5*(J.card:ℝ) ≤ 12*P.card)
    (hQ : 5*(J.card:ℝ) ≤ 12*Q.card) (hR : 5*(J.card:ℝ) ≤ 12*R.card) :
    Q = R := by
  by_contra hn
  have hu : (P ∪ (Q ∪ R)).card ≤ J.card := card_le_card
    (union_subset hp.sub.1 (union_subset hq.sub.1 hr.sub.1))
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hd,he⟩)] at hu
  have hs : P.card + Q.card + R.card ≤ J.card + (Q ∩ R).card := by
    have hi := card_union_add_card_inter Q R
    omega
  have hh : (P.card:ℝ) + Q.card + R.card ≤ J.card + (Q ∩ R).card := by exact_mod_cast hs
  linarith only [hP,hQ,hR,hh,h.trace_quarter hq hr hn]

theorem Failure.outside_two (h : Failure W w f T J m)
    (hp : RowAt f J P) (hq : RowAt f J Q) :
    ∃ i ∈ J, i ∉ P ∧ i ∉ Q := by
  have hi : (P.card:ℝ)+Q.card < J.card := by linarith only [h.row_half hp,h.row_half hq]
  have hj : P.card+Q.card < J.card := by exact_mod_cast hi
  obtain ⟨i,hi,hn⟩ := not_subset.mp (show ¬ J ⊆ P ∪ Q from fun hh =>
    hj.not_ge ((card_le_card hh).trans (card_union_le P Q)))
  exact ⟨i,hi,not_or.mp (mt mem_union.mpr hn)⟩

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
