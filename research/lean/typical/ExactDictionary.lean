import LargeTail

/-!
# Exact coverage of uniform positive inputs

The solutions whose zero sets have size k recover every host bit. For one
piece, success is exactly membership in the dictionary. More generally the
number of successful hosts is bounded by the number of nonempty subfamilies
of allowed size. No random-graph estimates are used.
-/

namespace Typical.ExactDictionary
open Finset Filter
open scoped Classical Topology
noncomputable section

variable {n k M : ℕ}

/-- Testing a single potential host edge as a zero set reads that host bit. -/
theorem read_edge (H : Graph n k) (z : Edge n k) :
    z.val ∈ solutions (edges n k) H ↔ z ∈ H := by
  rw [clique_iff]
  refine ⟨fun h => h z (Subset.refl _), ?_⟩
  intro hz e he
  have heq : e.val = z.val := eq_of_subset_of_card_le he (by
    rw [(mem_powersetCard.mp e.property).2, (mem_powersetCard.mp z.property).2])
  exact (Subtype.ext heq : e = z).symm ▸ hz

theorem host_injective (n k : ℕ) :
    Function.Injective (solutions (edges n k)) := by
  intro H H' h
  ext z
  rw [← read_edge H z, ← read_edge H' z, h]

/-- A dictionary containing exactly one canonical piece for each host. -/
def complete (n k : ℕ) : Dictionary n :=
  (univ : Finset (Graph n k)).image (solutions (edges n k))

theorem complete_card (n k : ℕ) : (complete n k).card = 2^(n.choose k) := by
  rw [complete, card_image_of_injective _ (host_injective n k), card_univ,
    Fintype.card_finset, edge_count]

theorem exact_iff {D : Dictionary n} {S : Finset (Point n)} :
    represents D M 0 S ↔ ∃ A ⊆ D, A.card ≤ M ∧ A.biUnion id = S := by
  constructor
  · rintro ⟨A,ha,hc,he⟩
    rw [zero_mul] at he
    have hz : distance (A.biUnion id) S = 0 :=
      Nat.eq_zero_of_le_zero (by exact_mod_cast he)
    rw [distance, Nat.add_eq_zero_iff, card_eq_zero, card_eq_zero,
      sdiff_eq_empty_iff_subset, sdiff_eq_empty_iff_subset] at hz
    exact ⟨A, ha, hc, Subset.antisymm hz.2 hz.1⟩
  · rintro ⟨A,ha,hc,rfl⟩
    exact ⟨A,ha,hc,by simp [distance]⟩

theorem one_iff {D : Dictionary n} {S : Finset (Point n)} (hs : S.Nonempty) :
    represents D 1 0 S ↔ S ∈ D := by
  rw [exact_iff]
  constructor
  · rintro ⟨A,ha,hc,he⟩
    have hpos : 0 < A.card := by
      by_contra! h
      have he' := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
      rw [he'] at he
      simp at he
      exact hs.ne_empty he.symm
    obtain ⟨W,rfl⟩ := card_eq_one.mp (show A.card = 1 by omega)
    have h : W = S := by simpa using he
    exact h ▸ ha (mem_singleton_self _)
  · intro h
    exact ⟨{S}, singleton_subset_iff.mpr h, by simp, by simp⟩

/-- Every nonempty budget permits an exact family on all inputs. -/
theorem full_success (n k : ℕ) (hM : 0 < M) :
    successes (edges n k) (complete n k) M 0 = univ := by
  apply eq_univ_of_forall
  intro H
  refine mem_filter.mpr ⟨mem_univ _,exact_iff.mpr ?_⟩
  exact ⟨{solutions (edges n k) H},
    singleton_subset_iff.mpr (mem_image_of_mem _ (mem_univ _)), by rw [card_singleton]; omega, by simp⟩

theorem upper_exact (n k : ℕ) (hM : 0 < M) :
    ∃ D : Dictionary n, D.card = 2^(n.choose k) ∧
      (∀ H : Graph n k, represents D M 0 (solutions (edges n k) H)) ∧
      prob (successes (edges n k) D M 0) = 1 := by
  refine ⟨complete n k, complete_card _ _, ?_, ?_⟩
  · intro H
    have hm : H ∈ successes (edges n k) (complete n k) M 0 := by
      rw [full_success n k hM]
      exact mem_univ _
    exact (mem_filter.mp hm).2
  · rw [full_success n k hM, prob_univ]

/-- Noncanonical entries give no successful hosts for a one-member union. -/
theorem image_successes (hk : 0 < k) (D : Dictionary n) :
    (successes (edges n k) D 1 0).image (solutions (edges n k)) =
      D ∩ complete n k := by
  ext W
  rw [mem_image, mem_inter, complete, mem_image]
  constructor
  · rintro ⟨H,hh,rfl⟩
    exact ⟨(one_iff (empty_clique hk H)).mp (mem_filter.mp hh).2,
      H,mem_univ _,rfl⟩
  · rintro ⟨hW,H,_,rfl⟩
    exact ⟨H,mem_filter.mpr ⟨mem_univ _, (one_iff (empty_clique hk H)).mpr hW⟩,rfl⟩

theorem one_probability (hk : 0 < k) (D : Dictionary n) :
    prob (successes (edges n k) D 1 0) =
      ((D ∩ complete n k).card : ℝ) / (2 : ℝ)^(n.choose k) := by
  rw [prob, edge_count, ← image_successes hk D, card_image_of_injective _ (host_injective _ _)]

theorem one_bound (hk : 0 < k) (D : Dictionary n) :
    prob (successes (edges n k) D 1 0) ≤ (D.card : ℝ) / (2 : ℝ)^(n.choose k) := by
  rw [one_probability hk D]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_left))
    (by positivity)

/-- The bound is attained at every integral budget up to the host count. -/
theorem attainable (hk : 0 < k) {b : ℕ} (hb : b ≤ 2^(n.choose k)) :
    ∃ D : Dictionary n, D.card = b ∧
      prob (successes (edges n k) D 1 0) = (b : ℝ) / (2 : ℝ)^(n.choose k) := by
  rw [← complete_card] at hb
  obtain ⟨D,hd⟩ := powersetCard_nonempty.mpr hb
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hd
  exact ⟨D,hc,by rw [one_probability hk, inter_eq_left.mpr hs,hc]⟩

/-- With arbitrary overlaps, the chosen members still form a nonempty
subfamily of size at most M. The empty solution family is impossible. -/
theorem many_card (hk : 0 < k) (D : Dictionary n) (M : ℕ) :
    (successes (edges n k) D M 0).card ≤
      ∑ i ∈ range M, D.card.choose (i+1) := by
  let choices := (range M).biUnion fun i => D.powersetCard (i+1)
  have hsub : (successes (edges n k) D M 0).image (solutions (edges n k)) ⊆
      choices.image (fun A => A.biUnion id) := by
    intro W hw
    obtain ⟨H,hh,rfl⟩ := mem_image.mp hw
    obtain ⟨A,ha,hc,he⟩ := exact_iff.mp (mem_filter.mp hh).2
    have hpos : 0 < A.card := by
      by_contra! h
      rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero h),biUnion_empty] at he
      exact (empty_clique hk H).ne_empty he.symm
    exact mem_image.mpr ⟨A,mem_biUnion.mpr ⟨A.card-1,mem_range.mpr (by omega),
      mem_powersetCard.mpr ⟨ha,by omega⟩⟩,he⟩
  rw [← card_image_of_injective _ (host_injective n k)]
  apply (card_le_card hsub).trans
  apply card_image_le.trans
  unfold choices
  exact card_biUnion_le.trans (by simp [card_powersetCard])

theorem many_bound (hk : 0 < k) (D : Dictionary n) (M : ℕ) :
    prob (successes (edges n k) D M 0) ≤
      ((∑ i ∈ range M, D.card.choose (i+1) : ℕ) : ℝ) / (2 : ℝ)^(n.choose k) := by
  rw [prob, edge_count]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (many_card hk D M)) (by positivity)

theorem one_gap (hk : 0 < k) (D : Dictionary n) {ε : ℝ}
    (hD : (D.card : ℝ) ≤ (2 : ℝ)^((1-ε) * n.choose k)) :
    prob (successes (edges n k) D 1 0) ≤ (2 : ℝ)^(-(ε * n.choose k)) := by
  apply (one_bound hk D).trans
  apply (div_le_div_of_nonneg_right hD
    (by positivity : (0 : ℝ) ≤ 2^(n.choose k))).trans
  rw [← Real.rpow_natCast, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
    show (1-ε) * n.choose k - (n.choose k : ℝ) = -(ε * n.choose k) by ring]

/-- No recovery, concentration or other random-graph input is needed
for the zero-error, one-piece lower bound. -/
theorem one_tendsto_zero (hk : 2 ≤ k) {ε : ℝ} (he : 0 < ε)
    (D : ∀ n, Dictionary n)
    (budget : ∀ᶠ n : ℕ in atTop, ((D n).card : ℝ) ≤
      (2 : ℝ)^((1-ε) * n.choose k)) :
    Tendsto (fun n => prob (successes (edges n k) (D n) 1 0)) atTop (𝓝 0) := by
  have hk' : 0 < k := by omega
  have ht := gap_tendsto hk' (show 0 < 8*ε by positivity)
  rw [show 8*ε/8 = ε by ring] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards with n
    unfold prob
    positivity
  · filter_upwards [budget] with n hn
    exact one_gap hk' (D n) hn

end
end Typical.ExactDictionary
