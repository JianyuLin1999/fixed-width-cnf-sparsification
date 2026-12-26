import SplitPool

/-!
# A disjoint pair of maximum total size
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}

structure Match (f : I → Finset V) (J P Q : Finset I) : Prop where
  first : RowAt f J P
  second : RowAt f J Q
  apart : Disjoint P Q
  largest : ∀ R, RowAt f J R → Disjoint P R → R.card ≤ Q.card
  reverse : ∀ R, RowAt f J R → Disjoint Q R → R.card ≤ P.card

theorem Match.symm (p : Match f J P Q) : Match f J Q P :=
  ⟨p.second,p.first,p.apart.symm,p.reverse,p.largest⟩

theorem Family.matching (h : Family W w f T) (hj : 1 < J.card) :
    ∃ P Q, Match f J P Q := by
  classical
  obtain ⟨A,ha⟩ := h.exists_row hj
  have hs : (pool W f J A).Nonempty := by
    by_contra! he
    have hx := h.gain ha
    change 1 ≤ mass w (pool W f J A) at hx
    rw [he,mass,sum_empty] at hx
    norm_num at hx
  obtain ⟨v,hv⟩ := hs
  obtain ⟨hb,hd⟩ := ha.neighbor hv
  let L := (J.powerset ×ˢ J.powerset).filter fun z =>
    RowAt f J z.1 ∧ RowAt f J z.2 ∧ Disjoint z.1 z.2
  have hin {P Q : Finset I} (hp : RowAt f J P) (hq : RowAt f J Q) (he : Disjoint P Q) :
      (P,Q) ∈ L :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr hp.sub.1,mem_powerset.mpr hq.sub.1⟩,
      hp,hq,he⟩
  obtain ⟨⟨P,Q⟩,hm,hl⟩ := exists_max_image L (fun z => z.1.card+z.2.card) ⟨_,hin ha hb hd⟩
  obtain ⟨hp,hq,he⟩ := (mem_filter.mp hm).2
  refine ⟨P,Q,hp,hq,he,fun R hr hd => ?_,fun R hr hd => ?_⟩
  · exact Nat.le_of_add_le_add_left (hl _ (hin hp hr hd))
  exact Nat.le_of_add_le_add_right (hl _ (hin hr hq hd.symm))

theorem Family.oriented (h : Family W w f T) (hj : 1 < J.card) :
    ∃ P Q, Match f J P Q ∧ extra W w f J P ≤ extra W w f J Q := by
  obtain ⟨P,Q,hp⟩ := h.matching hj
  rcases le_total (extra W w f J P) (extra W w f J Q) with hx|hx
  · exact ⟨_,_,hp,hx⟩
  exact ⟨_,_,hp.symm,hx⟩

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
