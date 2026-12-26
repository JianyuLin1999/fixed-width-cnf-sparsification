import LogRankBudget

/-!
# The price bound at the last rank
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

theorem through_cover (hu : Covers G H) (hv : Covers K G) : Covers K H := by
  constructor
  · intro E he
    obtain ⟨F,hf,hfe⟩ := hu.1 E he
    obtain ⟨S,hs,hsf⟩ := hv.1 F hf
    exact ⟨S,hs,hsf.trans hfe⟩
  intro S hs
  obtain ⟨hn,F,hf,hsF⟩ := hv.2 S hs
  obtain ⟨_,E,he,hfe⟩ := hu.2 F hf
  exact ⟨hn,E,he,hsF.trans hfe⟩

variable [DecidableEq V]

theorem singletons (hr : ranked H W 1)
    (hh : ∀ X ∈ K, Legal H X) : H ⊆ pins (boundary W K ∅) := by
  intro E he
  obtain ⟨hn,hw,hc⟩ := hr E he
  obtain ⟨i,hi⟩ := hn
  have hs : {i} = E := eq_of_subset_of_card_le (singleton_subset_iff.mpr hi)
    (by simpa using hc)
  refine mem_image.mpr ⟨i,mem_filter.mpr ⟨hw hi,?_⟩,hs⟩
  intro hm
  exact hh _ hm E he hs.ge

theorem initial_bound (ht : Trial W P p K f) (hr : ranked H W 1)
    (hh : ∀ X ∈ K, Legal H X) (hq : 0 < q) (hx : Heavy q x H) :
    P * x ≤ q * allowance 1 * action W P p K f := by
  let S := boundary W K ∅
  have hu : p*S.card ≤ ent W p f := by
    apply missing_cost ht.prob (filter_subset _ _)
    intro X hx h
    refine disjoint_left.mpr fun i hi hv => ?_
    exact (mem_filter.mp hi).2 (ht.ideal.lower (singleton_subset_iff.mpr hv) (ht.inside _ hx h))
  have hb := hx H (own_cover (fun E he => (hr E he).1))
  have hc : bill q H ≤ q * (S.card:ℝ) := by
    have hl := singletons hr hh
    rw [bill_sum]
    refine (sum_le_sum_of_subset_of_nonneg hl (fun _ _ _ => pow_nonneg hq.le _)).trans ?_
    have hm : ∀ E ∈ pins S, q^E.card = q := by
      intro E he
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      simp
    rw [sum_congr rfl hm,sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_image_le) hq.le
  have he : P*(S.card:ℝ) ≤ allowance 1 * action W P p K f := by
    norm_num [allowance]
    linarith [mul_le_mul_of_nonneg_right ht.times.lo (show (0:ℝ) ≤ S.card by positivity),
      ht.lower,ht.nn]
  linarith only [mul_le_mul_of_nonneg_left (hb.trans hc) ht.times.pos.le,
    mul_le_mul_of_nonneg_left he hq.le]

end
end Flagship.Containers.Routing.Erasure
