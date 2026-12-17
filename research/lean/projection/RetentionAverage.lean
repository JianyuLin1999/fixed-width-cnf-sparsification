import RelevantPremises

/-!
# Integrating only the premises that could contain a forbidden set
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}


variable [Fintype I] [DecidableEq I]
  {Ω : Finset X} {μ : X → ℝ} {A : X → Finset I} {f : X → I → Finset V}
  {D S W Z : Finset (Finset V)} {R T : X → Finset V} {F : X → Masks I k → Finset V}
  {a q : ℝ}

theorem relevant_average
    (hk : 2 ≤ k) (hg : 1 ≤ g) (hd : 0 < d) (ha : 1 ≤ a)
    (hp : a ≤ g*floorMass k)
    (hμ : ∀ x, 0 ≤ μ x) (hr : ∀ x, R x ∈ D)
    (h : ∀ x ∈ Ω, Display (R x) (T x) (A x) (f x) (F x))
    (hn : ∀ x ∈ Ω, FullFails (A x) (F x) Z) (hw : Controlled S W)
    {S' : Finset (Finset V)}
    (hfree : ∀ x ∈ Ω, Works (footprint (R x) S') (T x) (A x) (f x) d r →
      Works (footprint (R x) S) (T x) (A x) (f x) d r)
    (hs : ∀ B ∈ D, Certificate Ω μ T A f q d r (footprint B S')) :
    ∑ x ∈ Ω, μ x * correct g (F x) W ≤
      (D.card*Real.exp (-(r:ℝ)/2) + Real.exp (-(loss k d))^r) * mass μ Ω +
      (∑ x ∈ Ω, μ x * incorrect g (A x) (F x) (W \ Z))/a^r := by
  let P := fun B x => Works (footprint B S') (T x) (A x) (f x) d r
  let E := Ω.filter fun x => ¬ P (R x) x
  let J := fun B => Ω.filter fun x => ¬ P B x
  have he : E ⊆ D.biUnion J := by
    intro x hx
    exact mem_biUnion.mpr ⟨R x,hr x,mem_filter.mpr (mem_filter.mp hx)⟩
  have hc := mass_cover hμ D J he (fun B hB => (hs B hB).failure hd)
  have hh : ∑ x ∈ Ω, μ x * correct g (F x) W ≤
      mass μ E + Real.exp (-(loss k d))^r * mass μ Ω +
      (∑ x ∈ Ω, μ x * incorrect g (A x) (F x) (W \ Z))/a^r := by
    rw [mass,mass,mul_sum,sum_div,sum_filter,← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    have hm := hμ x
    by_cases hh : P (R x) x
    · have hb := star_estimate hk hg hd ha hp (h x hx) (hn x hx) hw (hfree x hx hh)
      rw [if_neg (not_not.mpr hh),zero_add,mul_comm _ (μ x),mul_div_assoc,← mul_add]
      exact mul_le_mul_of_nonneg_left hb hm
    rw [if_pos hh]
    have hb := incorrect_nn g (A x) (F x) (W \ Z)
    refine le_trans (mul_le_of_le_one_right hm (correct_le (by omega) _ _ _)) ?_
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  rw [add_mul,mul_assoc]
  exact hh.trans (add_le_add_left (add_le_add_left hc _) _)

end
end Robust.Explicit
