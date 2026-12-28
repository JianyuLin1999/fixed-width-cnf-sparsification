import SeventeenCells

/-!
# At most two complementary partitions into triples
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S A B : Finset I} {m : ℕ} {i j k l : I} {v₀ : V}

theorem SixChoice.two_axes (a : SixChoice W w f T J Q)
    (ho : ∀ i, Pure H W w T (f i))
    (ha : RowAt f Q A) (hb : RowAt f Q B) (he : A.card = 3) (hf : B.card = 3)
    (hc : (A ∩ B).card = 2) (hr : RowAt f Q R) (hg : R.card = 3) :
    R = A ∨ R = Q \ A ∨ R = B ∨ R = Q \ B := by
  by_contra! hh
  obtain ⟨har,hat,hbr,hbt⟩ := hh
  have hd : ((Q \ A) ∩ (Q \ B)).card = 2 := by
    have hu := card_union_add_card_inter A B
    rw [show (Q \ A) ∩ (Q \ B) = Q \ (A ∪ B) by ext; simp; tauto,
      card_sdiff_of_subset (union_subset ha.sub.1 hb.sub.1),a.size]
    omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (A \ B).card by rw [card_sdiff,inter_comm]; omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (B \ A).card by rw [card_sdiff]; omega)
  obtain ⟨hia,hib⟩ := mem_sdiff.mp hi
  obtain ⟨hjb,hja⟩ := mem_sdiff.mp hj
  have hat' := Ne.symm (sdiff_flip hr.sub.1 ha.sub.1 hat)
  have hbt' := Ne.symm (sdiff_flip hr.sub.1 hb.sub.1 hbt)
  by_cases h : i ∈ R
  · exact a.third_position ho ha hb hr he hf hg har.symm hbr.symm hat' hbt' hc hd hia hib h hja hjb
  exact a.third_position ho ha hb (a.opposite ho hr hg) he hf
    (by rw [card_sdiff_of_subset hr.sub.1,a.size,hg]) hat' hbt'
    (by rw [Finset.sdiff_sdiff_eq_self hr.sub.1]; exact har.symm)
    (by rw [Finset.sdiff_sdiff_eq_self hr.sub.1]; exact hbr.symm)
    hc hd hia hib (mem_sdiff.mpr ⟨ha.sub.1 hia,h⟩) hja hjb

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
