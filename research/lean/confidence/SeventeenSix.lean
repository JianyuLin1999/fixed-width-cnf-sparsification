import SeventeenDouble
import SeventeenSingle
import SeventeenAxes
import SeventeenGrid
import SeventeenEightSquareSix

/-!
# Eliminating all remaining six-row configurations
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S A B : Finset I} {m : ℕ} {i j k l : I} {v₀ : V}

theorem SixChoice.traces (a : SixChoice W w f T J Q)
    (ho : ∀ i, Pure H W w T (f i)) (hR : RowAt f Q R) (hb : 3 ≤ R.card) :
    R.card = 3 := by
  obtain ⟨v,hv⟩ := hR.witness
  have hs : RowAt f J (omissions f J v) := by
    obtain ⟨i,hi,hi'⟩ := hR.some_out
    obtain ⟨j,hj⟩ := hR.ne
    rw [←hv] at hi' hj
    refine ⟨⟨filter_subset _ _,fun h => hi' (mem_omissions.mpr
      ⟨hi,(mem_omissions.mp (h (a.row.sub.1 hi))).2⟩)⟩,
      ⟨j,mem_omissions.mpr ⟨a.row.sub.1 (mem_omissions.mp hj).1,(mem_omissions.mp hj).2⟩⟩,v,rfl⟩
  have h := a.bad.four_inter a.n a.row hs (by
    intro e
    rw [omissions_inside a.row.sub.1,←e,inter_self] at hv
    exact hR.sub.2 hv.subset)
  rw [←omissions_inside a.row.sub.1,hv] at h
  by_contra hne
  exact a.no_four ho hR (by omega)

theorem SixChoice.at_most_one (a : SixChoice W w f T J Q)
    (ho : ∀ i, Pure H W w T (f i))
    (ha : RowAt f Q A) (he : A.card = 3) (hb : RowAt f Q B) (hf : B.card = 3) :
    B = A ∨ B = Q \ A := by
  have h₀ (S) (hs : RowAt f Q S) (hg : S.card = 3) (h : (A ∩ S).card = 2) : False := by
    have hd : ((Q \ A) ∩ (Q \ S)).card = 2 := by
      have hu := card_union_add_card_inter A S
      rw [show (Q \ A) ∩ (Q \ S) = Q \ (A ∪ S) by ext; simp; tauto,
        card_sdiff_of_subset (union_subset ha.sub.1 hs.sub.1),a.size]
      omega
    exact a.double_split ho ha hs he hg h hd fun _ hr ht =>
      a.two_axes ho ha hs he hg h hr (a.traces ho hr ht)
  have h₁ : (A ∩ B).card ≠ 2 := h₀ B hb hf
  have h₂ : (A ∩ (Q \ B)).card ≠ 2 := h₀ _ (a.opposite ho hb hf) (by rw [card_sdiff_of_subset hb.sub.1,a.size,hf])
  rw [show A ∩ (Q \ B) = A \ B by
    ext i; simp only [mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,ha.sub.1 h.1,h.2⟩⟩,card_sdiff,inter_comm] at h₂
  have h₃ := card_le_card (show A ∩ B ⊆ A from inter_subset_left)
  by_cases h : (A ∩ B).card = 3
  · exact Or.inl ((eq_of_subset_of_card_le inter_subset_right (by omega : B.card ≤ (A ∩ B).card)).symm.trans
      (eq_of_subset_of_card_le inter_subset_left (by omega)))
  have hzero : (A ∩ B).card = 0 := by omega
  have hh : A ∩ B = ∅ := card_eq_zero.mp hzero
  refine Or.inr (eq_of_subset_of_card_le ?_ ?_)
  · intro i hi
    exact mem_sdiff.mpr ⟨hb.sub.1 hi,fun h => notMem_empty i (hh ▸ mem_inter.mpr ⟨h,hi⟩)⟩
  · rw [card_sdiff_of_subset ha.sub.1,a.size,he,hf]

theorem Failure.exclude_six (a : Failure W w f T J 4)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hn : J.card = 17) (hz : left W w f T J < 5)
    (hu : ∀ R, RowAt f J R → R.card ≤ 6) : False := by
  obtain ⟨Q,hq⟩ := a.choose_six ho hn hz hu
  apply a.grid_six hw hr hc ho hn hz hu hq.row hq.size
  intro A ha
  by_contra! hb
  have he := hq.traces ho ha hb
  exact hq.single_split ho ha he (hq.opposite ho ha he)
    fun _ hs ht => hq.at_most_one ho ha he hs (hq.traces ho hs ht)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
