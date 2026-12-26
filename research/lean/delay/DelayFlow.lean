import DelayGrid

/-!
# Integrating a pointwise differential inequality for independent arrivals
-/
namespace Flagship.Containers.Routing.Delay
open Finset Function Fragments Real
open Profile Pivotal Precision Precision.Spectrum
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {w : V → ℝ} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z M T L u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

theorem start (W : Finset V) (w : V → ℝ) (f : Finset V → ℝ) : mean W w 0 f = f ∅ := by
  induction W using Finset.induction_on with
  | empty => simp [mean,Profile.line]
  | @insert i W hi ih => simp [insert_mean hi,ih]

theorem flow_bound (hw : ∀ v, 0 ≤ w v) (ht : 0 ≤ t)
    (hd : ∀ X ⊆ W, gen W w f X ≤ (-T)*f X) :
    mean W w t f ≤ exp (-(t*T)) * f ∅ := by
  let F := fun x => exp (x*T)*mean W w x f
  let D := fun x => exp (x*T) * (T*mean W w x f + mean W w x (gen W w f))
  have hf (x : ℝ) : HasDerivAt F (D x) x := by
    have he : HasDerivAt (fun y => exp (y*T)) (exp (x*T)*T) x := by
      exact (((hasDerivAt_id' x).mul_const T).exp).congr_deriv (by simp)
    exact (he.mul (Profile.rate W w x f)).congr_deriv (by unfold D; ring)
  have hn : AntitoneOn F (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun x _ => (hf x).continuousAt.continuousWithinAt)
      (fun x _ => (hf x).differentiableAt.differentiableWithinAt)
    intro x hx
    have hp : 0 ≤ x := interior_subset hx
    have hh := Profile.monotone hp (fun v _ => hw v) hd
    rw [Profile.times] at hh
    rw [(hf x).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith only [hh])
  have he := hn (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr ht) ht
  simp only [F,zero_mul,exp_zero,one_mul,start] at he
  rw [exp_neg,←div_eq_inv_mul,le_div_iff₀' (exp_pos _)]
  exact he

theorem mass_nonneg (hw : ∀ v, 0 ≤ w v) (hs : 0 ≤ s)
    (H : Graph V) (W X : Finset V) :
    0 ≤ mean W w s (fun Y => okay H (X ∪ Y)) := by
  apply le_trans (Profile.fixed W w s 0).ge
  apply Profile.monotone hs (fun v _ => hw v)
  intro _ _
  unfold okay
  split <;> norm_num

theorem later_le (hw : ∀ v, 0 ≤ w v) (hs : 0 ≤ s) (H : Graph V)
    (W X : Finset V) (n : ℕ) :
    mean W w (n*s) (fun Y => okay H (X ∪ Y)) ≤
      mean W w s (fun Y => okay H (X ∪ Y)) ^ n := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,start,pow_zero]
    unfold okay
    split <;> norm_num
  | succ n ih =>
    let g := fun Y => okay H (X ∪ Y)
    have he (Y : Finset V) : mean W w s (fun U => g (Y ∪ U)) ≤
        g Y * mean W w s g := by
      by_cases hy : Legal H (X ∪ Y)
      · have hg : g Y = 1 := if_pos hy
        rw [hg,one_mul]
        apply Profile.monotone hs (fun v _ => hw v)
        intro U _
        unfold g okay
        split
        · next hl => rw [if_pos (hl.mono (union_subset_union_right subset_union_right))]
        split <;> norm_num
      have hg : g Y = 0 := if_neg hy
      rw [hg,zero_mul,←Profile.fixed W w s 0]
      apply Profile.monotone hs (fun v _ => hw v)
      intro U _
      exact le_of_eq (if_neg fun h => hy (h.mono (union_subset_union_right subset_union_left)))
    rw [Nat.cast_succ,add_mul,one_mul,compose,pow_succ]
    have hl := Profile.monotone (by positivity : 0 ≤ (n:ℝ)*s)
      (fun v _ => hw v) (W:=W) (fun Y _ => he Y)
    simp_rw [mul_comm _ (mean W w s g)] at hl
    rw [Profile.times,mul_comm (mean W w s g)] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right ih (mass_nonneg hw hs H W X))

end
end Flagship.Containers.Routing.Delay
