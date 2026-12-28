import SeventeenPackTest

/-!
# The cost of two four-traces covering seven labels
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I}

/-- Restrict a realized row to a nonempty proper trace. -/
theorem RowAt.tri_trace (h : RowAt f J R) (hs : Q ⊆ J)
    (hn : 0 < (Q ∩ R).card) (hc : (Q ∩ R).card < Q.card) :
    RowAt f Q (Q ∩ R) := by
  obtain ⟨v,hv⟩ := h.witness
  refine ⟨⟨inter_subset_left,fun hh => hc.not_ge (card_le_card hh)⟩,card_pos.mp hn,v,?_⟩
  rw [←hv]
  ext i
  simp only [mem_omissions,mem_inter]
  exact ⟨fun hi => ⟨hi.1,hs hi.1,hi.2⟩,fun hi => ⟨hi.1,hi.2.2⟩⟩

theorem Family.tri_price (a : Family W w f T) (ho : ∀ i, Pure H W w T (f i))
    (hs : Separated w f Q) (hq : Q.card = 7) (hr : RowAt f Q R) (ht : RowAt f Q S)
    (he : R.card = 4) (hf : S.card = 4) (hu : Q ⊆ R ∪ S) :
    7/2 < left W w f T Q := by
  by_contra! hx
  have hb := a.three_strict ho (hs.sub ht.sub.1) (by omega)
  have hh := a.cover ht (b:=2) (by
    intro U hU hd
    have hur : U ⊆ R := fun i hi =>
      (mem_union.mp (hu (hU.sub.1 hi))).resolve_right (fun hh => disjoint_left.mp hd hh hi)
    have hcard := card_le_card (union_subset ht.sub.1 hU.sub.1)
    rw [card_union_of_disjoint hd] at hcard
    have h' : U.card ≤ 2 := by
      by_contra! hbig
      have hi : RowAt f R U := by
        have h₁ : (R ∩ U) = U := Subset.antisymm inter_subset_right (subset_inter hur Subset.rfl)
        rw [←h₁]
        exact hU.tri_trace hr.sub.1 (by rw [h₁]; omega) (by rw [h₁]; omega)
      have hs' := a.three_strict ho (hs.sub hU.sub.1) hbig
      linarith only [hx,hs',a.price_drop hi,a.price_drop hr]
    exact_mod_cast h')
  rw [hq,hf] at hh
  norm_num at hh
  linarith only [hh,hb,hx,left_drop (W:=W) (w:=w) (T:=T) ht (le_refl _)]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
