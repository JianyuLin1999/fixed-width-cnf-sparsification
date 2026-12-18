import DyadBoxes

/-!
# Two-sided estimates for arbitrary costs including strict inequalities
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

theorem box_lower (ht : 0 < t) (hx : 0 ≤ x) (hu : x < 1)
    (i m : ℕ) (strict : Bool) :
    avoidBox (i+1) t ^ m * exp (-(t*x)) ≤ worst (i+1) (m+x) t strict := by
  let F (δ : ℝ) := avoidBox (i+1) (t+δ)^m * exp (-(t*x+δ))
  have he : Continuous F := by unfold F avoidBox; fun_prop
  have := nhdsWithin_Ioi_neBot (le_refl (0:ℝ))
  have h : F 0 ≤ worst (i+1) (m+x) t strict := by
    refine le_of_tendsto (he.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    obtain ⟨y,hy,hl⟩ := box_construction ht hδ hx hu i m strict
    exact hl.trans (le_csSup (bounded _ _ _ _) hy)
  simpa only [F,add_zero] using h

theorem worst_upper (hz : 0 < z) (hz' : z ≤ 1/16) (ht : (10000/z^2)^4 ≤ t)
    (hx : 0 ≤ x) (hu : x < 1) (m : ℕ) (strict : Bool) :
    worst 2 (m+x) t strict ≤ exp (-((t-log 2-4*z)*(m+x))) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  obtain ⟨y,hy,_⟩ := box_construction ht0 zero_lt_one hx hu 1 m strict
  refine csSup_le ⟨y,hy⟩ ?_
  intro a ha
  obtain ⟨W,H,p,q,hq,hp,hp',he,hr,hc,_,rfl⟩ := ha
  rw [←he] at ht ⊢
  exact sampling hr hq hp hp' hz hz' ht hc (by positivity)

theorem bracket_rank_two (hz : 0 < z) (hz' : z ≤ 1/16) (ht : (10000/z^2)^4 ≤ t)
    (hx : 0 ≤ x) (hu : x < 1) (m : ℕ) (strict : Bool) :
    (2-exp (-t))^m ≤ exp (t*(m+x))*worst 2 (m+x) t strict ∧
    exp (t*(m+x))*worst 2 (m+x) t strict ≤ exp ((log 2+4*z)*(m+x)) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  constructor
  · have hl := mul_le_mul_of_nonneg_left (box_lower ht0 hx hu 1 m strict)
      (exp_pos (t*(m+x))).le
    have he : exp t*avoidBox 2 t = 2-exp (-t) := by
      have hi : exp t*exp (-t) = 1 := by rw [←exp_add,add_neg_cancel,exp_zero]
      unfold avoidBox
      linarith [congrArg (fun y => y*exp (-t)) hi]
    refine le_trans (le_of_eq ?_) hl
    rw [←he,mul_pow,←exp_nat_mul,mul_add,exp_add,show (1:ℕ)+1=2 by rfl]
    rw [show t*m = m*t by ring]
    have hi : exp (t*x)*exp (-(t*x)) = 1 := by rw [←exp_add,add_neg_cancel,exp_zero]
    linear_combination - (exp (m*t)*avoidBox 2 t^m)*hi
  · refine (mul_le_mul_of_nonneg_left (worst_upper hz hz' ht hx hu m strict)
      (exp_pos _).le).trans ?_
    rw [←exp_add]
    exact exp_le_exp.mpr (by linarith)

end
end Flagship.Containers.Routing.Precision.Dyad
