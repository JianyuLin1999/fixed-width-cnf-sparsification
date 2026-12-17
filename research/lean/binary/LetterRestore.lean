import LetterSections

/-!
# A nonempty flat section retaining a designated coordinate
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {B : ℝ} {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}


theorem section_exists (hp : 0 < M) (hb : 1 ≤ B)
    (hm : (M:ℝ)^m < W.card * B^L.card) :
    ∃ I Z, Z ⊆ W ∧ Z.Nonempty ∧ Frozen I Z ∧ (L ∩ I).Nonempty ∧ Flat I Z (B/M) := by
  let A := (univ ×ˢ W.powerset).filter fun u : Finset (Fin m) × Finset (Fin m → Fin M) =>
    Frozen u.1 u.2
  have ha : (univ,W) ∈ A :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_powerset_self _⟩,by
      change Frozen univ W; simp [Frozen]⟩
  obtain ⟨⟨I,Z⟩,hi,hmax⟩ := exists_max_image A (fun u => score L B u.1 u.2) ⟨_,ha⟩
  have h₁ : 1 < score L B I Z := by
    refine lt_of_lt_of_le ?_ (hmax _ ha)
    change 1 < score L B univ W
    rw [score,inter_univ,card_univ,Fintype.card_fin,lt_div_iff₀ (by positivity),one_mul]
    exact hm
  have hz : Z ⊆ W := mem_powerset.mp (mem_product.mp (mem_filter.mp hi).1).2
  have hf : Frozen I Z := (mem_filter.mp hi).2
  refine ⟨I,Z,hz,?_,hf,?_,?_⟩
  · by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    norm_num [score,h] at h₁
  · by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [score,h,card_empty,pow_zero,mul_one,lt_div_iff₀ (by positivity),one_mul] at h₁
    exact (not_lt_of_ge hf.le) (by exact_mod_cast h₁)
  intro J hj R hr hh
  refine score_le (L := L) hp hb hj (hmax (I \ J,R) ?_)
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_powerset.mpr (hr.trans hz)⟩,?_⟩
  change Frozen (I \ J) R
  intro w hw v hv i hi
  by_cases hu : i ∈ J
  · exact hh _ hw _ hv _ hu
  exact hf _ (hr hw) _ (hr hv) _ (fun h => hi (mem_sdiff.mpr ⟨h,hu⟩))

end
end Flagship.Binary
