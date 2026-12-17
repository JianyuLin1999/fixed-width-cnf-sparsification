import TunedScale

/-!
# Word loss with restoration calibrated to the label dimension
-/
namespace Flagship.Tuned
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {d k n m : ℕ}

open Restore Challenge
variable {I A P X U Ω : Type*}
  [DecidableEq I] [DecidableEq A] [DecidableEq P]
  [Fintype I] [Fintype A] [Fintype P] [Fintype U] [Fintype Ω]
  [Nonempty A] [Nonempty U] [Nonempty Ω]

/-- The three local estimates of the polynomial sampler. The domain U
contains full challenges and Ω the independent on-graph choices. -/
structure GridLaw (k d : ℕ) (Z : A → Set P)
    (draw : U → Finset P) (sample : A → Ω → Finset P) : Prop where
  full : ∀ u, (draw u).card = k
  onGraph : ∀ a o, ↑(sample a o) ⊆ Z a
  pointwise : ∀ p, ∑ a, point Z p a ≤ price d * Fintype.card A
  internal : ∀ M : Finset P → Finset P, (∀ Y, (M Y).card ≤ k) →
    (∀ Y, Disjoint (M Y) Y) →
    ∑ a, internalRate Z sample M a ≤ price d * k * Fintype.card A
  variance : ∀ T : Finset P → Prop,
    let ρ := deletedDensity draw k T
    ∑ a, (hitRate sample T a - ρ)^2 ≤ (2 * (k:ℝ) * ρ / (2:ℝ)^d) * Fintype.card A

/-- The fixed slots are sets of zeros in the original
assignment, so the width hypothesis never has to be transferred across
a change of formula. -/
theorem word_bound (a : Valid k d) (Z : A → Set P)
    (draw : U → Finset P) (sample : A → Ω → Finset P)
    (geom : GridLaw k d Z draw sample)
    (E : I × P ↪ X) (F G : Formula X)
    (width : ∀ c ∈ G, c.card ≤ k) (sound : ∀ b, Sat G b → Sat F b)
    (good : Finset I) (many : Fintype.card I ≤ 8 * good.card)
    (illegal : ∀ i ∈ good, Illegal E draw F i) (free : ∀ i ∈ good, Free E draw G i) :
    density (Words E Z G) ≤ cutoff d (Fintype.card I) := by
  by_contra! heavy
  obtain ⟨_,S,x,rst⟩ := restore _ good d many heavy
  obtain ⟨i,hg,hi⟩ := rst.survives
  let T := fun Y => Test G (patch (fixed E Z S x) (slot E i) Y)
  let ρ := deletedDensity draw k T
  have hk' : 0 < k := by have := a.hk;omega
  have hmin : 1/(4*(k:ℝ)) ≤ ρ := density_lower G _ _ draw hk' geom.full width
    (violates E draw F G i (illegal i hg) sound _) (free i hg)
  have hρ : 0 ≤ ρ := le_trans (by positivity) hmin
  choose M L hM hdis hL other rescue using lists E Z G k width S x i
  let W := fiber (Words E Z G) S x
  have hw : W.Nonempty := ⟨x,rst.representative⟩
  let queries := fun o a => L (sample a o)
  have main : ∀ w ∈ W, hitRate sample T (w i) ≤ internalRate Z sample M (w i) +
      (∑ o, ∑ z ∈ queries o (w i), point Z z.2 (w z.1)) / Fintype.card Ω := by
    intro w hw'
    obtain ⟨hmem,agree⟩ := mem_fiber.mp hw'
    have acc : ¬ Test G (zeros E Z w) := by
      rw [test_iff]
      exact not_not.mpr (mem_filter.mp hmem).2
    unfold hitRate internalRate
    rw [← add_div, ← sum_add_distrib]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact sum_le_sum fun o _ => rescue (sample (w i) o) w agree acc (geom.onGraph _ _)
  have h := Rescue.necessary hw rst.flat (factor_pos _).le hi queries k
    (fun o a => hL (sample a o)) (fun o a => other (sample a o))
    (point Z) (fun _ _ => nonneg _) (price d) (by unfold price; positivity)
    geom.pointwise (hitRate sample T) (internalRate Z sample M)
    (fun _ => div_nonneg (sum_nonneg fun _ _ => nonneg _) (by positivity))
    (geom.internal M hM hdis) main ρ hρ _ (geom.variance T)
  exact (local_gap hρ hmin a).not_ge h

end
end Flagship.Tuned
