import SixtyFiveStrict

/-!
# Traces through a label outside two rows
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {A B C D J K L P Q R S X Y : Finset I} {i j k : I}

theorem Family.outside_two (a : Family W w f T)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hz : left W w f T J < 7)
    (hn : 65 ≤ J.card) (hp : RowAt f J P) (hq : RowAt f J Q) :
    ∃ k, k ∈ J \ (P ∪ Q) := by
  have bound (R) (ht : RowAt f J R) : R.card ≤ 32 := by
    by_contra! hu
    linarith only [hz,a.price_drop ht,residual_six hw hr hc a.inj ho hu]
  obtain ⟨k,hk,hk'⟩ := not_subset.mp (show ¬J ⊆ P ∪ Q by
    intro h
    have := (card_le_card h).trans (card_union_le _ _)
    have := bound P hp
    have := bound Q hq
    omega)
  exact ⟨k,mem_sdiff.mpr ⟨hk,hk'⟩⟩

/-- The lower estimate comes from the one-unit demand at k. The upper
estimate is independent of the weight of the second pool. -/
theorem Family.exterior_trace (a : Family W w f T)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hz : left W w f T J < 7)
    (hp : RowAt f J P) (hq : RowAt f J Q) (hd : Disjoint P Q)
    (hk : k ∈ J \ (P ∪ Q)) (hn : 17 ≤ P.card) {d : ℕ}
    (h : (d:ℝ) < (2-extra W w f J Q) * P.card) :
    ∃ X, RowAt f J X ∧ Disjoint Q X ∧ k ∈ X ∧ RowAt f P (P ∩ X) ∧
      d < (P ∩ X).card ∧ (P ∩ X).card ≤ 16 := by
  obtain ⟨hk,hk'⟩ := mem_sdiff.mp hk
  obtain ⟨X,hX,hd',hkX,he⟩ : ∃ X, RowAt f J X ∧ Disjoint Q X ∧ k ∈ X ∧
      d < (P ∩ X).card := by
    by_contra! ht
    exact h.not_ge (a.trace_bound hq hp.sub.1 hd.symm hk (fun t => hk' (mem_union_right _ t))
      (fun R hR hd hk => by exact_mod_cast ht R hR hd hk))
  have hnX : ¬P ⊆ X := by
    intro ht
    obtain ⟨v,hv⟩ := hp.witness
    have hu : RowAt f X P :=
      ⟨⟨ht,fun t => hk' (mem_union_left _ (t hkX))⟩,hp.ne,v,by
        rw [omissions_inside hX.sub.1,hv,inter_eq_right.mpr ht]⟩
    linarith only [a.price_drop hu,a.price_drop hX,hz,seventeen_residual hw hr hc a.inj ho hn]
  have hA := hX.tri_trace hp.sub.1 (by omega)
    (card_lt_card ⟨inter_subset_left,fun h => hnX (h.trans inter_subset_right)⟩)
  refine ⟨X,hX,hd',hkX,hA,he,?_⟩
  by_contra! t
  linarith only [a.price_drop hp,a.price_drop hA,hz,seventeen_residual hw hr hc a.inj ho t]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
