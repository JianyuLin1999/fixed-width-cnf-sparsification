import QuadDozenUnion

/-!
# A five-point complement has to be a donor
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S L : Finset I}

theorem Family.quad_small_donor (a : Family W w f T)
    (ho : ∀ i, Pure H W w T (f i)) (hs : Separated w f P)
    (hq : RowAt f P Q) (hb : (P \ Q).card = 5)
    (hx : extra W w f P Q < 3/2) (hz : left W w f T (P \ Q) < 7/2) :
    RowAt f P (P \ Q) := by
  obtain ⟨F,hF,hd,h₄⟩ : ∃ F, RowAt f P F ∧ Disjoint Q F ∧ 4 ≤ F.card := by
    by_contra! ht
    have hh := a.cover hq (b:=3) (fun S hS hD => by
      exact_mod_cast Nat.le_of_lt_succ (ht S hS hD))
    have he : (P.card:ℝ) = Q.card + 5 := by
      rw [card_sdiff_of_subset hq.sub.1] at hb
      exact_mod_cast (show P.card = Q.card + 5 by omega)
    linarith only [hh,he,hx]
  have hsub := QuadDozen.contained hF hd
  by_contra h
  have hlt : F.card < (P \ Q).card := card_lt_card
    ⟨hsub,fun hh => h ((Subset.antisymm hsub hh) ▸ hF)⟩
  have he : F.card = 4 := by omega
  have hf : RowAt f (P \ Q) F := by
    have h := hF.tri_trace (show P \ Q ⊆ P from sdiff_subset)
      (by rw [inter_eq_right.mpr hsub];omega) (by rw [inter_eq_right.mpr hsub];omega)
    rwa [inter_eq_right.mpr hsub] at h
  obtain ⟨i,hi,hi'⟩ := hf.some_out
  have hh := QuadDozen.bill a hq hsub (empty_subset _) hi (b:=4) (c:=2) (by
    intro S hS hD
    rw [empty_inter,card_empty]
    have hc : (F ∩ S).card ≤ 4 := (card_le_card inter_subset_left).trans_eq he
    split
    next hiS =>
      have hs' := QuadDozen.contained hS hD
      have hn : ¬ F ⊆ S := by
        intro ht
        have h₁ : insert i F ⊆ S := insert_subset hiS ht
        have h₂ := card_le_card h₁
        rw [card_insert_of_notMem hi'] at h₂
        exact h ((eq_of_subset_of_card_le hs' (by omega)) ▸ hS)
      have hlt' := card_lt_card (show F ∩ S ⊂ F from
        ⟨inter_subset_left,fun ht => hn (ht.trans inter_subset_right)⟩)
      by_contra! hu
      have ht := hS.tri_trace hF.sub.1 (by omega) hlt'
      have h₃ := a.three_strict ho (hs.sub (inter_subset_left.trans hF.sub.1))
        (show 3 ≤ (F ∩ S).card by omega)
      linarith only [a.price_drop ht,a.price_drop hf,hz,h₃]
    next => omega)
  rw [he,card_empty] at hh
  push_cast at hh
  linarith only [hh,hx]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
