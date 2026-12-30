import SixtyFiveBalance

/-!
# Incidence bounds with an exceptional set
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {A B C D J K L P Q R S X Y : Finset I} {i j k : I}

theorem Family.missing_cost (a : Family W w f T)
    (hp : RowAt f J P) (hk : k ∈ J) (hn : k ∉ P) :
    mass w (pool W f J P ∩ f k) ≤ extra W w f J P - 1 := by
  have h : 1 ≤ mass w (pool W f J P \ f k) := by
    rw [pool_charge hk]
    exact a.charge hp hk hn
  have e : mass w (pool W f J P ∩ f k) + mass w (pool W f J P \ f k) =
      extra W w f J P := sum_inter_add_sum_sdiff _ _ _
  linarith only [h,e]

/-- The incidence count charges at most c labels per unit outside U and
all labels inside U. The two weights must add up to the pool weight. -/
theorem Family.count_cap (a : Family W w f T)
    (hp : RowAt f J P) (hs : A ⊆ J) (hd : Disjoint P A)
    {U : Finset V} {c r : ℝ} (hu : mass w U ≤ r) (hn : c ≤ A.card)
    (hh : ∀ v ∈ pool W f J P, v ∉ U → ((A ∩ omissions f J v).card:ℝ) ≤ c) :
    ((A.card:ℝ)-c) * (1-r) ≤ c * (extra W w f J P - 1) := by
  let D := pool W f J P
  have h₁ : (A.card:ℝ) ≤ mass w D * c + mass w (D ∩ U) * (A.card - c) := by
    refine (a.count hp hs hd).trans ?_
    have eq : D ∩ U = D.filter (fun v => v ∈ U) := by ext;simp
    rw [eq,mass,mass,sum_filter,sum_mul,sum_mul,← sum_add_distrib]
    refine sum_le_sum fun v hv => ?_
    split
    · have ht : ((A ∩ omissions f J v).card:ℝ) ≤ A.card := by
        exact_mod_cast card_le_card inter_subset_left
      linarith only [mul_le_mul_of_nonneg_left ht (a.pos v)]
    · rw [zero_mul,add_zero]
      exact mul_le_mul_of_nonneg_left (hh v hv ‹_›) (a.pos v)
  have h₂ : mass w (D ∩ U) ≤ r := (a.mono inter_subset_right).trans hu
  change _ ≤ c * (mass w D - 1)
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hn)]

theorem Family.nine_price (a : Family W w f T)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hn : 9 ≤ A.card) : 4 ≤ left W w f T A := by
  by_contra! h
  have := (a.count_restriction hw hr hc ho A).trans
    (at_most_eight (a.remaining (card_pos.mp (by omega))) h)
  omega

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
