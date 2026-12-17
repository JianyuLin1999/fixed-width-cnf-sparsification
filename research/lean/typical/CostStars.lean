import QuietStars

/-!
# Local insertion cost is controlled by the sampled sum of degrees
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}
open Extensions Induced Signal Moments Blocks Links Packing
variable {γ β η θ ρ p R ξ δ : ℝ}
variable {Z σ : ℝ} {l m : ℕ}
variable {e : ℝ} {φ ψ : Point n → ℝ}


theorem one_faces (X : Point n) : short 2 X = insert ∅ (excluded X) := by
  ext Y
  simp only [mem_short,mem_insert,excluded,mem_image]
  constructor
  · rintro ⟨h,hc⟩
    by_cases he : Y = ∅
    · exact Or.inl he
    obtain ⟨v,rfl⟩ := card_eq_one.mp (show Y.card = 1 by have := card_pos.mpr (nonempty_iff_ne_empty.mpr he);omega)
    exact Or.inr ⟨v,singleton_subset_iff.mp h,rfl⟩
  rintro (rfl|⟨v,hv,rfl⟩)
  · simp
  simp [hv]

theorem row_strike (S Y : Point n) (G : Finset (Point n)) :
    row (strike S G) Y = row (excluded S) Y ∪ row G Y := by
  ext v
  simp only [mem_row,mem_union,strike]
  tauto

theorem star_charge (S : Point n) (G : Finset (Point n)) (H : Graph n 2) (v : Fin n) :
    freq H (strike S G) {v} ≤ 2*(degreeAt G v:ℝ)/n := by
  have he : (row G {v}).card ≤ degreeAt G v := by
    unfold degreeAt
    apply card_le_card_of_injOn (fun w => insert w {v})
    · intro w hw
      exact mem_filter.mpr ⟨(mem_row.mp hw).2,by simp⟩
    intro u hu w hw h
    change insert u ({v} : Point n) = insert w {v} at h
    have hx : u ∈ insert w ({v} : Point n) := h ▸ (mem_insert_self u {v})
    exact (mem_insert.mp hx).resolve_right (mem_row.mp hu).1
  have hy : row (strike S G) {v} = row G {v} := by simp [row_strike,row_excluded]
  rw [freq,hy,card_singleton,pow_one,mul_comm]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((card_le_card inter_subset_left).trans he))
      (by norm_num)) (by positivity)

theorem empty_charge (hg : Uniform G 2) (H : Graph n 2) (S : Point n) :
    freq H (strike S G) ∅ = vertexRate S := by
  have he : row G ∅ = ∅ := by
    refine eq_empty_of_forall_notMem fun v hv => ?_
    simpa using hg _ (mem_row.mp hv).2
  simp [freq,row_strike,row_excluded,he,vacant_next,vertexRate]

theorem strike_cost (hg : Uniform G 2) (H : Graph n 2) (S X : Point n) :
    cost H (strike S G) 2 X ≤ vertexRate S + (2/n:ℝ)*∑ v ∈ X, (degreeAt G v:ℝ) := by
  rw [cost,one_faces,sum_insert (by simp [excluded]),empty_charge hg,excluded,
    sum_image (by intro u _ v _ h;simpa using h),mul_sum]
  refine add_le_add le_rfl (sum_le_sum fun v _ => ?_)
  exact (star_charge S G H v).trans_eq (by ring)

end
end Typical.Survival
