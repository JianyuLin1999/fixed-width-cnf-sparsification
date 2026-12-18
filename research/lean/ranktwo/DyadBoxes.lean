import DyadCopies
import PeakRounding

/-!
# Matching examples with arbitrarily many full units and one residual part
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

def avoidBox (r : ℕ) (t : ℝ) := 1-(1-exp (-t))^r

theorem box_nonnegative (r : ℕ) (ht : 0 ≤ t) : 0 ≤ avoidBox r t :=
  sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith)))
    (sub_le_self _ (exp_pos _).le))

theorem box_construction (ht : 0 < t) (hδ : 0 < δ) (hx : 0 ≤ x) (hu : x < 1)
    (i m : ℕ) (strict : Bool) :
    ∃ y ∈ outcomes (i+1) (m+x) t strict,
      avoidBox (i+1) (t+δ)^m * exp (-(t*x+δ)) ≤ y := by
  obtain ⟨j,n,q,hq,hp,hm,hn,ha,hb⟩ := fine_grid ht hδ hx hu.le
  let X₀ := min (j*q:ℝ) 1
  have hj : x < X₀ := lt_min hm hu
  obtain ⟨W,H,hr,hc,he⟩ := exact_boxes hq zero_le_one le_rfl hn hn i
  obtain ⟨U,G,hr',hc',he'⟩ := exact_boxes hq (hx.trans hj.le) (min_le_right _ _)
    (min_le_left _ _) hn 0
  have hu' : ranked G U (i+1) := fun E h =>
    ⟨(hr' _ h).1,(hr' _ h).2.1,(hr' _ h).2.2.trans (by omega)⟩
  have h1 : Costly H (fun _ => q) 1 := by
    apply lower (fun _ => hq)
    simpa only [Fragments.price,prod_const]
  have h2 : Costly G (fun _ => q) X₀ := by
    apply lower (fun _ => hq)
    simpa only [Fragments.price,prod_const]
  obtain ⟨D,K,hK,hA,hB⟩ := attach hp hq hr hu' h1 h2 m
  refine ⟨_,outcome_of hp (mul_pos ht hq).le hq (mul_div_cancel_right₀ t hq.ne')
    hK hA (add_lt_add_right hj (m:ℝ)) strict,?_⟩
  have he₁ := he _ hp
  rw [←pow_succ'] at he₁
  have h0 : 0 ≤ 1-(1-t*q)^n := sub_nonneg.mpr (pow_le_one₀
    (sub_pos.mpr hp).le (sub_le_self _ (mul_pos ht hq).le))
  have hl : avoidBox (i+1) (t+δ) ≤ coin W (t*q) (okay H) := by
    unfold avoidBox
    linarith only [he₁,pow_le_pow_left₀ h0 (sub_le_sub_left hb 1) (i+1)]
  have hg : exp (-(t*x+δ)) ≤ coin U (t*q) (okay G) := by
    have hd := he' _ hp
    rw [pow_zero,mul_one] at hd
    linarith only [hd,ha]
  have hf := box_nonnegative (i+1) (add_pos ht hδ).le
  rw [hB]
  exact mul_le_mul (pow_le_pow_left₀ hf hl m) hg (exp_pos _).le
    (pow_nonneg (hf.trans hl) _)

end
end Flagship.Containers.Routing.Precision.Dyad
