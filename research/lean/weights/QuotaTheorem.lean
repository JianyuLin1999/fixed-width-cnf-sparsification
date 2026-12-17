import QuotaModel

/-!
# Full price, with leading coefficient tending to one
-/
namespace Flagship.Containers.Routing.Profile
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {labels : Finset J} {Outer : Graph J} {cost : J → ℝ} {source : Finset V → Finset J}
variable {keys : Finset I} {pool : I → Finset V} {tags : I → Finset J}
variable {emit : I → Finset V → Finset J} {o e₀ : I} {σ : J → I} {ρ : J → Graph V}
variable {area : J → Finset V} {C : Graph J}

theorem intensity (hm : Model H W π d) (hd : 1 ≤ d) (hL : 1 ≤ L)
    (hp : 0 < p) (hu : p ≤ 1) (hq : 0 < q) (ht : 1024*d*L^3*q ≤ p) :
    ∃ G, Covers G H ∧ law W p (okay H) ≤
      Real.exp (-((1 - 3/(4*L))*(p/q)*bill q G)) := by
  obtain ⟨hT,hk⟩ := conditions hd hL hq ht
  obtain ⟨G,hg,he⟩ := (represent hm hL hp hu hq hT).apply hp.le
    (strength_pos hL hp hq) hq.le hL hk
  have hnn : 0 ≤ bill q G := sum_nonneg fun _ _ => prod_nonneg fun _ _ => hq.le
  exact ⟨G,hg,he.trans (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right (final_rate hL hp hq) hnn)))⟩

theorem probability (hm : Model H W π d) (hd : 1 ≤ d) (hL : 1 ≤ L)
    (hp : 0 < p) (hu : p ≤ 1) (hq : 0 < q) (ht : 1024*d*L^3*q ≤ p) :
    ∃ G, Covers G H ∧ coin W p (okay H) ≤
      Real.exp (-((1 - 3/(4*L))*(p/q)*bill q G)) := by
  obtain ⟨G,hg,he⟩ := intensity hm hd hL hp hu hq ht
  refine ⟨G,hg,(compare_coin hp.le hu W ?_).trans he⟩
  intro X Y hxy
  by_cases hy : Legal H Y
  · have hx : Legal H X := fun E he hs => hy E he (hs.trans hxy)
    simp [okay,hx,hy]
  · rw [okay,if_neg hy,okay]
    split <;> norm_num

end
end Flagship.Containers.Routing.Profile
