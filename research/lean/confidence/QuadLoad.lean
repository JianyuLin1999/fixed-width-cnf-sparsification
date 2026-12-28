import QuadLoadHit

/-!
# The total charge from two witness distributions
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W U X Y : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J Q P A B N R S K : Finset I} {i j k : I}

variable {b c L : ℝ}

private theorem pure_charge (a : Failure W w f T J 5) (hn : J.card = 33)
    (hp : RowAt f J P) (hr : RowAt f J R) (hs : R.card ≤ 15) (hu : R ⊆ P)
    (d : Witness f J P Q K b) (e : Witness f J Q P K c) (hb : 2/7 ≤ b) :
    (R.card:ℝ) * (d.avoid R + e.avoid R) ≤ 15 := by
  by_cases he : R = P
  · subst R
    rw [d.miss_self,zero_add]
    have ht : (P.card:ℝ) ≤ 15 := by exact_mod_cast hs
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (e.miss_bound P)).trans ht
  have ht : (R.card:ℝ) ≤ 8 := by
    have h := QuadDozen.eighthalf a hn hr hp he
    rw [inter_eq_left.mpr hu] at h
    exact_mod_cast h
  obtain ⟨i,hi⟩ := hr.ne
  have hh : d.avoid R + e.avoid R ≤ 12/7 := by
    linarith only [d.miss_point (hu hi) hi,e.miss_bound R,hb]
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg R.card),ht]

/-- Blend the point and average bounds on the better covered side, so
that both sides have the same coefficient in the final quadratic. -/
private theorem combined_charge {r s u D E : ℝ} (h₁ : D + b ≤ 1)
    (h₂ : 4 * D + r * b ≤ 4) (h₃ : 4 * E + s * c ≤ 4)
    (hu : r + s = u) (hn : 0 ≤ u) (hc : 0 < c) (hbc : c ≤ b)
    (hl : (2 - b + c)^2 ≤ c * L) : u * (D + E) ≤ L := by
  have h₄ : 4 * D + r * c + 4 * (b - c) ≤ 4 := by
    apply le_of_mul_le_mul_left _ (hc.trans_le hbc)
    linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hbc),
      mul_le_mul_of_nonneg_left h₂ hc.le]
  have ha : 4 * (D + E) + u * c ≤ 4 * (2 - b + c) := by
    rw [←hu]
    linarith only [h₃,h₄]
  apply le_of_mul_le_mul_left _ hc
  linarith only [mul_le_mul_of_nonneg_left ha (mul_nonneg hc.le hn),hl,
    sq_nonneg (c*u-2*(2-b+c))]

theorem Failure.cross_load (a : Failure W w f T J 5) (hn : J.card = 33)
    (hp : RowAt f J P) (hq : RowAt f J Q) (hd : Disjoint P Q)
    (hk : K = J \ (P ∪ Q)) (hl : K.Nonempty) {b c L : ℝ}
    (hb : (b = 4/9 ∧ c = 4/9 ∧ L = 9) ∨ (b = 8/17 ∧ c = 3/7 ∧ L = 9) ∨
      (b = 8/19 ∧ c = 2/7 ∧ L = 13))
    (d : Witness f J P Q K b) (e : Witness f J Q P K c)
    (hr : RowAt f J R) (ht : Disjoint K R) (hs : R.card ≤ 15) :
    (R.card:ℝ) * (d.avoid R + e.avoid R) ≤
      if Disjoint P R ∨ Disjoint Q R then 15 else L := by
  have hc : 2/7 ≤ c ∧ c ≤ b ∧ (2 - b + c)^2 ≤ c * L := by
    rcases hb with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> norm_num
  have hu : R ⊆ P ∪ Q := by
    intro i hi
    by_contra hh
    exact disjoint_left.mp ht (hk.symm ▸ mem_sdiff.mpr ⟨hr.sub.1 hi,hh⟩) hi
  split
  next h =>
    rcases h with h|h
    · rw [add_comm]
      exact pure_charge a hn hq hr hs (fun _ hi => (mem_union.mp (hu hi)).resolve_left
        (fun hh => disjoint_left.mp h hh hi)) e d hc.1
    exact pure_charge a hn hp hr hs (fun _ hi => (mem_union.mp (hu hi)).resolve_right
      (fun hh => disjoint_left.mp h hh hi)) d e (hc.1.trans hc.2.1)
  next h =>
    obtain ⟨h₁,h₂⟩ := not_or.mp h
    obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp h₁
    have he : ((P ∩ R).card:ℝ) + (Q ∩ R).card = R.card := by
      have ha : Disjoint (P ∩ R) (Q ∩ R) := hd.mono inter_subset_left inter_subset_left
      exact_mod_cast (show (P ∩ R).card + (Q ∩ R).card = R.card by
        rw [←card_union_of_disjoint ha,←union_inter_distrib_right,inter_eq_right.mpr hu])
    exact combined_charge (d.miss_point hi hi')
      (d.miss_average a hp hq hd hk hl hr ht h₂)
      (e.miss_average a hq hp hd.symm (by rw [union_comm,hk]) hl hr ht h₁)
      he (Nat.cast_nonneg _) (lt_of_lt_of_le (by norm_num) hc.1) hc.2.1 hc.2.2

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
