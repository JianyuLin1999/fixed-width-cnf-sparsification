import AnchorTheorem
import WindowCeiling

/-!
# Charging a missing clique only once
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

namespace Hit

/-- A deletion which leaves a factor contains all the uncovered vertices. -/
theorem forced_in (hs : available G (Δ+1) S) : unhit Δ G ⊆ S := by
  obtain ⟨M,⟨hr,hp⟩,rfl⟩ := hs
  have hm : M ⊆ cliques G (Δ+1) := by
    intro U hu
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hr.1 U hu⟩,?_⟩
    exact fun _ he => hp (mem_biUnion.mpr ⟨U,hu,he⟩)
  exact sdiff_subset_sdiff (Subset.refl _) (biUnion_subset_biUnion_of_subset_left id hm)

theorem absent_count (hn : 0 < n) (h : ¬isolatedCount Δ G ≤ 0) (k : ℕ) :
    ((layer n k).card:ℝ) ≤ (∑ U ∈ layer n k, mark (¬available G (Δ+1) U)) +
      (layer n k).card * ((k:ℝ)/n) := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (unhit Δ G).card from lt_of_not_ge h)
  have ht := sample_le hn (le_refl k) {v}
  rw [card_singleton,pow_one] at ht
  have he : ∑ U ∈ layer n k, mark ({v} ⊆ U) = ((above k {v}).card:ℝ) := by
    rw [above,←sum_boole]
    exact sum_congr rfl (fun U _ => by by_cases he : {v} ⊆ U <;> simp [mark,he])
  rw [←he] at ht
  refine le_trans ?_ (add_le_add le_rfl ht)
  rw [←sum_add_distrib]
  conv_lhs => rw [←mul_one ((layer n k).card:ℝ),←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun U _ => ?_
  by_cases hs : available G (Δ+1) U
  · rw [mark_true (singleton_subset_iff.mpr (forced_in hs hv))]
    exact le_add_of_nonneg_left (mark_nonneg _)
  rw [mark_true hs]
  exact le_add_of_nonneg_right (mark_nonneg _)

def missing (n Δ : ℕ) (p : ℝ) :=
  coin (pairs n) p fun G => mark (¬isolatedCount Δ G ≤ 0)

theorem subtract_obstruction (hn : 0 < n) (G : Host n) (Δ k : ℕ) :
    ((layer n k).card:ℝ) * (mark (¬almostEvery G (Δ+1) k) +
      15 * mark (¬isolatedCount Δ G ≤ 0)) ≤
       16 * (∑ U ∈ layer n k, mark (¬available G (Δ+1) U)) +
       16 * ((layer n k).card * ((k:ℝ)/n)) := by
  by_cases h : ¬isolatedCount Δ G ≤ 0
  · rw [mark_true h]
    have hl := mul_le_mul_of_nonneg_left (mark_upper (¬almostEvery G (Δ+1) k))
      (show 0 ≤ ((layer n k).card:ℝ) by positivity)
    linarith [absent_count hn h k]
  rw [mark_false h,mul_zero,add_zero]
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  by_cases hm : almostEvery G (Δ+1) k
  · rw [mark_false (not_not.mpr hm),mul_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => mark_nonneg _)
  rw [mark_true hm,mul_one]
  exact le_of_not_ge hm

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
