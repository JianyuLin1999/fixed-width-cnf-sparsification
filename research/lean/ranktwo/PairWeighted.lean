import PairBipartite
import ConfidenceSites

/-!
# Adding all forced singleton tests before the two-part estimate
-/
namespace Flagship.Containers.Routing.Pair
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H : Graph V} {L R A B W : Finset V}
variable {w : V → ℝ} {t T : ℝ}

open Precision Profile

theorem delete_cost (hw : ∀ i, 0 < w i) (hT : Costly H w T) (S : Finset V) :
    Costly (outside H S) w (T - ∑ v ∈ S, w v) := by
  intro G hg
  apply sub_le_iff_le_add'.mpr
  rw [←sites_price]
  exact (hT _ (recover hg)).trans (union_bill hw _ _)

theorem forced (hd : Disjoint A W) (ha : ∀ v ∈ A, ({v} : Finset V) ∈ H)
    (w : V → ℝ) (t : ℝ) :
    survive H (A ∪ W) w t =
      Real.exp (-(t * ∑ v ∈ A, w v)) * survive (outside H A) W w t := by
  let Z := survive (outside H A) W w t
  have he (X : Finset V) (hx : X ⊆ A) :
      mean W w t (fun Y => okay H (X ∪ Y)) = Z * (if Disjoint A X then 1 else 0) := by
    by_cases hs : Disjoint A X
    · have hz := disjoint_iff_inter_eq_empty.mp hs
      rw [inter_eq_right.mpr hx] at hz
      rw [if_pos hs,mul_one]
      apply same _ w t
      intro Y hy
      have hh : Legal H (X ∪ Y) ↔ Legal (outside H A) Y := by
        rw [hz,empty_union]
        exact ⟨fun h E he => h E (mem_filter.mp he).1,
          fun h E he hE => h E (mem_filter.mpr ⟨he,hd.symm.mono_left (hE.trans hy)⟩) hE⟩
      simp only [okay, hh]
    obtain ⟨v,hv,hX⟩ := not_disjoint_iff.mp hs
    rw [if_neg hs,mul_zero,←fixed W w t 0]
    apply same _ w t
    intro Y _
    exact if_neg (fun h : Legal H (X ∪ Y) =>
      h _ (ha v hv) (singleton_subset_iff.mpr (mem_union_left _ hX)))
  rw [survive,blocks hd,same he w t,Profile.times,missing Subset.rfl,mul_comm]

/-- After removing the vertices forbidden by singleton edges, every pair
must go between the specified two parts. Isolated vertices are allowed. -/
theorem weighted (hd : Disjoint A (L ∪ R)) (ha : ∀ v ∈ A, ({v} : Finset V) ∈ H)
    (hc : Cross (outside H A) L R) (hw : ∀ i, 0 < w i)
    (ht : 0 ≤ t) (hT : Costly H w T) :
    survive H (A ∪ (L ∪ R)) w t ≤ Real.exp (-(rateCurve 2 t * T)) := by
  rw [forced hd ha]
  refine (mul_le_mul_of_nonneg_left (bipartite hc hw ht (delete_cost hw hT A))
    (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,Real.exp_le_exp]
  have hb : rateCurve 2 t ≤ t := (rate_anti (by decide : 0 < 1) (by decide : 1 ≤ 2) ht).trans_eq
    (rate_leaf t)
  linarith only [mul_le_mul_of_nonneg_right hb
    (sum_nonneg (s:=A) (fun i _ => (hw i).le))]

end
end Flagship.Containers.Routing.Pair
