import QuadPairBill

/-!
# A thirteen-point donor cannot be paired with a larger cheap row
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S L : Finset I}

open QuadDozen

theorem Failure.pair_sizes (a : Failure W w f T J 5)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hn : J.card = 33) (hz : left W w f T J < 6)
    (hp : RowAt f J P) (hx : extra W w f J P < 3/2) (hb : 14 ≤ P.card)
    (hq : RowAt f J Q) (hd : Disjoint P Q) (he : 13 ≤ Q.card)
    (hy : extra W w f J Q < 3/2) :
    14 ≤ Q.card ∧ 42 < 2 * P.card + Q.card := by
  obtain ⟨i,hi⟩ := a.other_label hn hq hp
  obtain ⟨R,hR,hR',hiR,hb'⟩ := a.fam.dense_trace hq hy hp hd.symm hi
  have hip : i ∉ P := fun h => (mem_sdiff.mp hi).2 (mem_union_right _ h)
  have hh := eighthalf a hn hp hR (fun e => hip (e.symm ▸ hiR))
  have hg : (P ∩ R).card = 8 := by omega
  have hk : (R \ P).Nonempty := ⟨i,mem_sdiff.mpr ⟨hiR,hip⟩⟩
  refine ⟨?_,a.pair_bill hw hr hc ho hn hz hp hx (by omega) hq hd he hR hR' hg hk⟩
  by_contra! h
  have h₁ := a.eight_saturates hn hq hy hp hd.symm (by omega) hR hg hk
  have h₂ : P ∪ R = J \ Q := by
    refine Subset.antisymm (union_subset (contained hp hd.symm) (contained hR hR')) ?_
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
    by_cases h : j ∈ P
    · exact mem_union_left _ h
    exact mem_union_right _ (h₁ (mem_sdiff.mpr ⟨hj,fun t => (mem_union.mp t).elim h hj'⟩))
  have ht := card_union_add_card_inter P R
  rw [h₂,card_sdiff_of_subset hq.sub.1,hn,hg] at ht
  have hp' := a.fifteen_bound hw hr hc ho hn hz hp
  have h₃ : 13 ≤ R.card := by omega
  have h₄ := a.cheap_transfer hw hr hc ho hn hz hq hy hR hR' h₃
  have h₅ : (P \ R).Nonempty := card_pos.mp (by rw [card_sdiff,inter_comm R P];omega)
  have h₆ := a.pair_bill hw hr hc ho hn hz hR h₄ h₃ hq hR'.symm he hp hd.symm
    (by rwa [inter_comm]) h₅
  omega

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
