import DyadUniform
import PeakUniform

/-!
# Uniform rank-two avoidance in the Bernoulli model
-/
namespace Flagship.Containers.Routing.Precision.Dyad
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}
variable {σ θ η ρ θ₀ B₁ U₀ α₀ b₀ x₀ : ℝ} {y₀ : V}
open Real

theorem large_time (hr : ranked H W 2) (hw : ∀ v, 0 < w v)
    (hz : 0 < z) (hz' : z ≤ 1/16) (ht : (10000/z^2)^4 ≤ t)
    (hc : Costly H w T) (hT : 0 ≤ T) :
    survive H W w t ≤ exp (-((t-log 2-4*z)*T)) := by
  let M := √(√t)
  have ht' : 0 ≤ t := le_trans (by positivity) ht
  have he : M^4 = t := by
    unfold M
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt ht']
  have hb : 10000/z^2 ≤ M := by
    apply le_sqrt_of_sq_le
    apply le_sqrt_of_sq_le
    linarith only [ht]
  have hM : 10000 ≤ M*z^2 := (div_le_iff₀ (by positivity)).mp hb
  have hm : 100 ≤ M := le_trans ((le_div_iff₀ (by positivity)).mpr (by nlinarith)) hb
  simpa only [he] using uniform hr hw hm hz hz' hM hc hT

theorem sampling (hr : ranked H W 2) (hq : 0 < q) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hz : 0 < z) (hz' : z ≤ 1/16) (ht : (10000/z^2)^4 ≤ p/q)
    (hc : ∀ G, Covers G H → T ≤ ∑ F ∈ G, q^F.card) (hT : 0 ≤ T) :
    coin W p (okay H) ≤ exp (-((p/q-log 2-4*z)*T)) := by
  refine (ordinary hq hp hp' H W).trans (large_time hr (fun _ => hq) hz hz' ht ?_ hT)
  apply lower (fun _ => hq)
  simpa only [Fragments.price,prod_const]

end
end Flagship.Containers.Routing.Precision.Dyad
