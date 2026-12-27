import SplitWidthMinimal
import SplitPrior

/-!
# A row above one quarter at the first failing level
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W : Finset V} {w : V → ℝ} {T : ℝ} {m : ℕ}
variable {f : I → Finset V} {P J : Finset I}

/-- A two-unit drop leaves strictly fewer than a quarter of the labels. -/
theorem Failure.quarter_of_two (a : Failure W w f T J m) (hp : RowAt f J P)
    (hx : 2 ≤ extra W w f J P) : 4*(P.card:ℝ) < J.card := by
  have h := a.prior (by decide : 0 < 2) hp.sub.1 hp.ne
    (by simpa using left_drop (T:=T) hp hx)
  exact_mod_cast h

/-- Every row costing less than three has an actual point in its pool
whose omission row exceeds a quarter. A row witness need not belong to W. -/
theorem Failure.pool_quarter (a : Failure W w f T J m) (hp : RowAt f J P)
    (hx : extra W w f J P < 3) :
    ∃ v ∈ pool W f J P, (J.card:ℝ) < 4*((omissions f J v).card:ℝ) := by
  by_contra! h
  have hc := a.fam.count hp (Q:=J \ P) sdiff_subset
    (disjoint_left.mpr fun _ hi hh => (mem_sdiff.mp hh).2 hi)
  rw [card_sdiff_of_subset hp.sub.1,Nat.cast_sub (card_le_card hp.sub.1)] at hc
  have he : (J.card:ℝ)-P.card ≤ extra W w f J P * (J.card/4:ℝ) := by
    refine hc.trans ?_
    rw [show extra W w f J P = mass w (pool W f J P) from rfl,mass,sum_mul]
    refine sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (a.fam.pos v)
    have ht : (((J \ P) ∩ omissions f J v).card:ℝ) ≤ (omissions f J v).card := by
      exact_mod_cast card_le_card inter_subset_right
    linarith only [ht,h v hv]
  rcases le_total (extra W w f J P) 2 with h₂|h₂
  · linarith only [he,a.row_half hp,mul_le_mul_of_nonneg_right h₂ a.labels.le]
  linarith only [he,a.quarter_of_two hp h₂,mul_lt_mul_of_pos_right hx a.labels]

/-- The smaller price of a maximal disjoint pair is below three. -/
theorem Failure.oriented_cost (a : Failure W w f T J m) {Q : Finset I}
    (p : Match f J P Q) (hy : extra W w f J P ≤ extra W w f J Q) :
    extra W w f J P < 3 := by
  by_contra! hx
  exact a.many.not_ge (a.fam.far p hy a.cap.le (by norm_num) le_rfl (by linarith))

theorem Failure.above_quarter (a : Failure W w f T J m) :
    ∃ v ∈ living W f J, (J.card:ℝ) < 4*((omissions f J v).card:ℝ) := by
  have hj : 1 < J.card := lt_of_le_of_lt (Nat.one_le_pow m 2 (by decide)) a.size
  obtain ⟨P,Q,p,hy⟩ := a.fam.oriented hj
  obtain ⟨v,hv,hq⟩ := a.pool_quarter p.first (a.oriented_cost p hy)
  exact ⟨v,mem_filter.mpr ⟨(mem_core.mp (mem_sdiff.mp hv).1).1,
      (p.first.neighbor hv).1⟩,hq⟩

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
