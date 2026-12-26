import SplitTallPrice
import SplitTallRecount
import SplitWidthStructure

/-!
# The loss on a large row and the sum over opposite pairs
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V} {v₀ u₀ : V}
variable {w : V → ℝ} {t s x y p q z d T : ℝ}
variable {m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j : I}

theorem Failure.tall (a : Failure W w f T J m) (hv : v₀ ∈ large W f J) :
    2*left W w f T J - mass w (living W f J) - 1 ≤
      11*(1-mass w (largeOpp W f J (omissions f J v₀))) +
        (1-mass w (bloc W f J (omissions f J v₀))) +
        24*(1-2*(((omissions f J v₀).card:ℝ)/J.card)) := by
  obtain ⟨hl,ht⟩ := mem_filter.mp hv
  have hp := (mem_filter.mp hl).2
  exact a.tall_row hp ht (a.largeOpp_cost hp ht)

/-- Each pair of classes contributes twice the product on the left
and the sum of the squares on the right. The balanced charge avoids
choosing an orientation and allows classes of weight zero. -/
theorem Failure.tall_pair (a : Failure W w f T J m) :
    ∑ v ∈ large W f J, w v * mass w (largeOpp W f J (omissions f J v)) ≤
    ∑ v ∈ large W f J, w v * mass w (bloc W f J (omissions f J v)) := by
  apply sub_nonpos.mp
  rw [←sum_sub_distrib]
  refine le_trans ?_ (tallFlow_zero (W:=W) (w:=w) (f:=f) (J:=J)).le
  refine sum_le_sum fun v hv => ?_
  have hp := (mem_filter.mp (mem_filter.mp hv).1).2
  have he : ∀ u ∈ largeOpp W f J (omissions f J v),
      largeOpp W f J (omissions f J v) = bloc W f J (omissions f J u) := by
    intro u hu
    obtain ⟨hq,hd⟩ := hp.neighbor (mem_inter.mp hu).2
    exact a.largeOpp_bloc hp (mem_filter.mp hv).2 hq hd (mem_filter.mp (mem_inter.mp hu).1).2
  rw [tallFlow_row hv he,←mul_sub,mul_assoc]
  exact mul_le_mul_of_nonneg_left (imbalance_bound
    (sum_nonneg fun u _ => a.fam.pos u) (sum_nonneg fun u _ => a.fam.pos u)) (a.fam.pos v)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
