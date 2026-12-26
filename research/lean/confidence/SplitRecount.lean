import SplitActive
import SplitCount
import SplitMatch

/-!
# Keeping the mass of the exact opposite row
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

theorem Match.smaller (p : Match f J P Q) (hv : v₀ ∈ pool W f J P)
    (he : omissions f J v₀ ≠ Q) (hn : (Q ∩ omissions f J v₀).Nonempty) :
    RowAt f Q (Q ∩ omissions f J v₀) := by
  obtain ⟨hr,hd⟩ := p.first.neighbor hv
  refine ⟨⟨inter_subset_left,?_⟩,hn,v₀,?_⟩
  · intro hs
    exact he (eq_of_subset_of_card_le (Subset.trans hs inter_subset_right) (p.largest _ hr hd)).symm
  ext i
  simp only [mem_inter,mem_omissions]
  exact and_congr_right fun hi => (and_iff_right (p.second.sub.1 hi)).symm

theorem Family.recount (h : Family W w f T) (p : Match f J P Q)
    (hu : 0 ≤ x) (hs : ∀ R, RowAt f Q R → (R.card:ℝ) ≤ x) :
    (Q.card:ℝ) ≤ mass w (bloc W f J Q)*Q.card +
      (extra W w f J P-mass w (bloc W f J Q))*x := by
  let U := pool W f J P
  have he : bloc W f J Q = U.filter fun v => omissions f J v = Q := by
    refine Subset.antisymm (fun _ hv => mem_filter.mpr
      ⟨p.first.in_pool p.second p.apart hv,(mem_filter.mp hv).2⟩) ?_
    intro v hv
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨(mem_core.mp (mem_sdiff.mp hv).1).1,he⟩
  refine (h.count p.first p.second.sub.1 p.apart).trans ?_
  change (∑ v ∈ U, _) ≤ mass w (bloc W f J Q)*Q.card +
    (mass w U-mass w (bloc W f J Q))*x
  rw [he,mass,mass,sum_filter,←sum_sub_distrib,sum_mul,sum_mul,←sum_add_distrib]
  refine sum_le_sum fun v hv => ?_
  split
  next ha => simp [ha]
  next ha =>
    rw [zero_mul,zero_add,sub_zero]
    apply mul_le_mul_of_nonneg_left _ (h.pos v)
    by_cases hn : (Q ∩ omissions f J v).Nonempty
    · exact hs _ (p.smaller hv ha hn)
    rwa [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
