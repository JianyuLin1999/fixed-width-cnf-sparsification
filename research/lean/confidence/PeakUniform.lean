import PeakOptimal
import ConfidenceSharp

/-!
# The two-term bound for ordinary Bernoulli sampling
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}
variable {γ ρ θ ξ η ζ μ σ : ℝ}

omit [DecidableEq V] in
theorem ordinary (hq : 0 < q) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (H : Graph V) (W : Finset V) :
    coin W p (okay H) ≤ survive H W (fun _ => q) (p/q) := by
  rw [survive,Profile.constant_weight,div_mul_cancel₀ p hq.ne']
  refine compare_coin hp hp' W ?_
  intro X Y hxy
  by_cases hy : Legal H Y
  · have hu : Legal H X := fun E he hs => hy E he (hs.trans hxy)
    simp [okay,hy,hu]
  rw [okay,if_neg hy,okay]
  split <;> norm_num

theorem second_bernoulli (h : Late (i+1) (p/q) ζ) (hr : ranked H W (i+1))
    (hq : 0 < q) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hc : ∀ G, Covers G H → T ≤ ∑ F ∈ G, q^F.card) (hT : ζ ≤ T) (hu : T ≤ 1-2*ζ^2) :
    coin W p (okay H) ≤ Real.exp (-(p/q*T)) + (i+10*ζ)*Real.exp (-(p/q)) := by
  apply (ordinary hq hp hp' H W).trans
  apply two_terms h hr (fun _ => hq) _ hT hu
  apply lower (fun _ => hq)
  simpa only [Fragments.price,prod_const]

theorem boundary_bernoulli (h : Late r (p/q) ζ) (hr : ranked H W r)
    (hq : 0 < q) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hc : ∀ G, Covers G H → 1 ≤ ∑ F ∈ G, q^F.card) :
    coin W p (okay H) ≤ r*(1+8*ζ^2)*Real.exp (-(p/q)) := by
  apply (ordinary hq hp hp' H W).trans
  have hh : Costly H (fun _ => q) 1 := by
    apply lower (fun _ => hq)
    simpa only [Fragments.price,prod_const]
  simpa only [mul_one] using boundary h hr (fun _ => hq) hh (by norm_num) le_rfl

end
end Flagship.Containers.Routing.Precision
