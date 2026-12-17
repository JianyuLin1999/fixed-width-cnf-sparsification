import SurvivalLaw

/-!
# Counting marked incidences and projections to the next smaller rank
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
open Extensions

abbrev Token (n : ℕ) := (_ : Point n) × Fin n

def tokens (F : Finset (Point n)) : Finset (Token n) := univ.sigma (row F)

def touching (F : Finset (Point n)) (C : Point n) :=
  (tokens F).filter fun z => z.1 ⊆ C

theorem mem_token {z : Token n} : z ∈ tokens F ↔ z.2 ∉ z.1 ∧ insert z.2 z.1 ∈ F := by
  simp [tokens,mem_row]

theorem token_rank (hu : Uniform F (s+1)) {z : Token n} (hz : z ∈ tokens F) :
    z.1.card = s := by
  have ht := hu _ (mem_token.mp hz).2
  rw [card_insert_of_notMem (mem_token.mp hz).1] at ht
  omega

theorem token_count (hu : Uniform F h) : (tokens F).card ≤ h*F.card := by
  let f : Token n → Token n := fun z => ⟨insert z.2 z.1,z.2⟩
  have he : (tokens F).image f ⊆ (F.sigma (fun E => E) : Finset (Token n)) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_sigma.mpr ⟨(mem_token.mp hx).2,mem_insert_self _ _⟩
  have hinj : Set.InjOn f ↑(tokens F) := by
    let g : Token n → Token n := fun z => ⟨z.1.erase z.2,z.2⟩
    have hi (z : Token n) (hz : z ∈ tokens F) : g (f z) = z := by
      simp only [g,f,erase_insert (mem_token.mp hz).1]
    intro x hx y hy hxy
    exact (hi x hx).symm.trans ((congrArg g hxy).trans (hi y hy))
  have hh := card_le_card he
  rw [card_image_of_injOn hinj,card_sigma,sum_congr rfl hu,sum_const,smul_eq_mul,mul_comm] at hh
  exact hh

theorem touching_total (F : Finset (Point n)) (C : Point n) :
    (touching F C).card = ∑ Y ∈ C.powerset, (row F Y).card := by
  have he : touching F C = C.powerset.sigma (row F) := by
    ext z
    simp [touching,tokens,and_comm]
  rw [he,card_sigma]

theorem touching_union (F G : Finset (Point n)) (C : Point n) :
    (touching (F ∪ G) C).card ≤ (touching F C).card + (touching G C).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro z hz
  obtain ⟨ht,hs⟩ := mem_filter.mp hz
  obtain ⟨hv,he⟩ := mem_token.mp ht
  rcases mem_union.mp he with he|he
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_token.mpr ⟨hv,he⟩,hs⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_token.mpr ⟨hv,he⟩,hs⟩)

theorem cost_tokens (F : Finset (Point n)) (C : Point n) (h : ℕ) (H : Graph n 2) :
    cost H F h C ≤ ((touching F C).card:ℝ)*2^h/n := by
  have hh (Y) (hy : Y ∈ short h C) : freq H F Y ≤ (↑(row F Y).card:ℝ)*2^h/n := by
    exact div_le_div_of_nonneg_right (mul_le_mul
      (Nat.cast_le.mpr (card_le_card inter_subset_left))
      (pow_le_pow_right₀ (by norm_num) (mem_short.mp hy).2.le)
      (by positivity) (by positivity)) (by positivity)
  apply (sum_le_sum hh).trans
  rw [← sum_div,← sum_mul,touching_total,Nat.cast_sum]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _))
    (by positivity)) (by positivity)

end
end Typical.Survival
