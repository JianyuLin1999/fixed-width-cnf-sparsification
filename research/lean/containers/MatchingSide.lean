import MatchingProbability

/-!
# Lower bounds after partial and complete insertions into disjoint blocks
-/
namespace Flagship.Containers.Test
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {V : Type*} {r d i j k m n : ℕ} {a b p u x η : ℝ}

variable {I J : Type*} [DecidableEq V] {s : Finset I} {t : Finset J} {f : I → Finset V} {g : J → Finset V} {A X Y E : Finset V}


theorem side_nn (hp : 0 ≤ p) (hp' : p ≤ 1) (s : Finset I) (f : I → Finset V) (A : Finset V) :
    0 ≤ side p s f A := prod_nonneg fun _ _ => sub_nonneg.mpr (pow_le_one₀ hp hp')

theorem side_le (hp : 0 ≤ p) (hp' : p ≤ 1) (s : Finset I) (f : I → Finset V) (A : Finset V) :
    side p s f A ≤ 1 :=
  prod_le_one (fun _ _ => sub_nonneg.mpr (pow_le_one₀ hp hp'))
    (fun _ _ => sub_le_self _ (by positivity))

theorem part_lower (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1-p)
    (h : ¬ E ⊆ A) :
    a^(E ∩ A).card * (1-p^E.card) ≤ 1-p^(E \ A).card := by
  have ht : a ≤ 1 := by linarith
  by_cases hh : Disjoint E A
  · rw [disjoint_iff_inter_eq_empty.mp hh,card_empty,pow_zero,one_mul,sdiff_eq_self_of_disjoint hh]
  have hn := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp hh)
  have hv := card_pos.mpr (sdiff_nonempty.mpr h)
  refine (mul_le_of_le_one_right (pow_nonneg ha _) (sub_le_self _ (by positivity))).trans ?_
  refine (pow_le_of_le_one ha ht (by omega)).trans (ha'.trans ?_)
  exact sub_le_sub_left (pow_le_of_le_one hp hp' (by omega)) _

theorem side_lower (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1-p)
    (hd : (↑s : Set I).PairwiseDisjoint f) (h : avoids s f A) :
    a^(s.biUnion f ∩ A).card * side p s f ∅ ≤ side p s f A := by
  have he : s.biUnion f ∩ A = s.biUnion (fun i => f i ∩ A) := by
    ext v
    simp only [mem_biUnion,mem_inter]
    aesop
  have hd' : (↑s : Set I).PairwiseDisjoint (fun i => f i ∩ A) :=
    fun _ hi _ hj hn => (hd hi hj hn).mono inter_subset_left inter_subset_left
  rw [he,card_biUnion hd',← prod_pow_eq_pow_sum,side,side,← prod_mul_distrib]
  simp only [sdiff_empty]
  exact prod_le_prod (fun _ _ => mul_nonneg (pow_nonneg ha _)
    (sub_nonneg.mpr (pow_le_one₀ hp hp'))) (fun i hi => part_lower hp hp' ha ha' (h _ hi))

theorem side_empty (s : Finset I) (p : ℝ) (h : ∀ i ∈ s, (f i).card = m) :
    side p s f ∅ = (1-p^m)^s.card := by
  rw [side,← prod_const]
  exact prod_congr rfl (fun i hi => by rw [sdiff_empty,h i hi])

theorem complete (h : ¬ avoids s f A) (he : ∀ i ∈ s, (f i).card = m)
    (hd : Disjoint (s.biUnion f) (t.biUnion g)) :
    m + (t.biUnion g ∩ A).card ≤ A.card := by
  unfold avoids at h
  push Not at h
  obtain ⟨i,hi,h⟩ := h
  have hh : Disjoint (f i) (t.biUnion g ∩ A) :=
    hd.mono (fun _ hv => mem_biUnion.mpr ⟨_,hi,hv⟩) inter_subset_left
  rw [← he i hi,← card_union_of_disjoint hh]
  exact card_le_card (union_subset h inter_subset_right)

end
end Flagship.Containers.Test
