import QuotaRecipe

/-!
# Comparison model for a union of count patterns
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

theorem represent (hm : Model H W π d) (hL : 1 ≤ L) (hp : 0 < p)
    (hu : p ≤ 1) (hq : 0 < q) (hT : 1024*L^3*q ≤ p) :
    Representation H W (shapes L q π W H) (W.image π) (part π W)
      (menu L q (part π W)) (see L q (part π W)) (fun v => part π W v.1)
      (localTests L q (part π W)) (fare L q (part π W)) d q p (strength p q L) :=
  ⟨part_dis π W,menu_apart _ _ _,part_all π W,pattern_rank hm hL hq (hT.trans hu),
    fun i _ => pattern_once _ _ _ _ _ i,fun _ hx hl => pattern_valid hm hx hl _ _,
    back hm.based π L q,fun _ h => fare_pos hq _ _ h,fun o _ => signal hL hp hu hq hT _ o⟩

theorem conditions (hd : 1 ≤ d) (hL : 1 ≤ L) (hq : 0 < q)
    (h : 1024*d*L^3*q ≤ p) :
    1024*L^3*q ≤ p ∧ 64*d*L^2 ≤ strength p q L := by
  have hs : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hl : 0 < L := by linarith
  have hd' : (0:ℝ) < d := by linarith
  have hr : (1:ℝ)/2 ≤ 1-1/(2*L) := by
    have : 1/(2*L) ≤ 1/2 := by rw [div_le_iff₀ (by positivity)];linarith
    linarith
  have ht : 1024*d*L^3 ≤ p/q := by rwa [le_div_iff₀ hq]
  constructor
  · apply le_trans _ h
    rw [show 1024*↑d*L^3*q = (1024*L^3*q)*d by ring]
    exact le_mul_of_one_le_right (by positivity) hs
  · apply le_trans _ (mul_le_mul hr ht (by positivity) (by linarith))
    have hp : L^2 ≤ L^3 := pow_le_pow_right₀ hL (by decide)
    nlinarith [mul_le_mul_of_nonneg_left hp hd'.le,
      show 0 ≤ (d:ℝ)*L^2 by positivity]

theorem final_rate (hL : 1 ≤ L) (hp : 0 < p) (hq : 0 < q) :
    (1-3/(4*L))*(p/q) ≤ (1-1/(4*L))*strength p q L := by
  have hl : 0 < L := by linarith
  rw [strength,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  field_simp
  nlinarith

end
end Flagship.Containers.Routing.Profile
