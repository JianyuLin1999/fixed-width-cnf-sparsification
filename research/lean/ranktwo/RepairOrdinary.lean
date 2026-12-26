import RepairBernoulli

/-!
# The two obstructions to near equality for ordinary sampling
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

theorem ordinary_stability (hr : ranked H W 2) (ht : 0 < t) (hq : 0 < q) (hu : t*q < 1)
    (hg : Covers G H) (hτ : τ = Fragments.price (fun _ => q) G)
    (hc : Costly H (fun _ => q) τ) :
    max (strength t*rho H (fun _ => q) W) ((1-exp (-t))*(actual t q-t)*τ) ≤
      coinSlack H W t q τ ∧
    coinSlack H W t q τ ≤ upperRate (2*t)*rho H (fun _ => q) W + (2+4*t)*(actual t q-t)*τ :=
  ⟨ordinary_lower hr ht hq hu hc (hτ.symm ▸ nn (fun _ => hq) G),clock_upper hr ht hq hu hg hτ⟩

theorem finite_penalty (hr : ranked H W 2) (ht : 0 < t) (hq : 0 < q) (hu : t*q < 1)
    (hc : Costly H (fun _ => q) T) (hT : 0 ≤ T) :
    (1-exp (-t))*t^2/4*(q*T) ≤ coinSlack H W t q T := by
  have hh := (max_le_iff.mp (ordinary_lower hr ht hq hu hc hT)).2
  linarith only [hh,mul_le_mul_of_nonneg_right (actual_lower ht hq hu)
    (mul_nonneg (sub_nonneg.mpr (safe_time ht.le)) hT)]

theorem small_draws (hr : ranked H W 2) (ht : 0 < t) (hq : 0 < q) (hu : t*q ≤ 1/2)
    (hg : Covers G H) (hτ : τ = Fragments.price (fun _ => q) G) :
    coinSlack H W t q τ ≤ upperRate (2*t)*rho H (fun _ => q) W + (2+4*t)*2*t^2*(q*τ) := by
  have hn : 0 ≤ τ := hτ.symm ▸ nn (fun _ => hq) G
  linarith only [clock_upper hr ht hq (by linarith only [hu]) hg hτ,
    mul_le_mul_of_nonneg_left (actual_upper hq hu) (show 0 ≤ (2+4*t)*τ by positivity)]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
