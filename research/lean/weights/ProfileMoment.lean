import ProfileSlope

/-!
# A comparison between the generating polynomial and its linear part
-/
namespace Flagship.Containers.Routing.Profile
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}

open Pivotal

def multi (H : Graph V) (w : V → ℝ) (t : ℝ) (Z : Finset V) :=
  ∑ F ∈ (core H Z).powerset.erase ∅, ∏ v ∈ F, factor w t v

theorem weighted (hb : Based H W) (ht : 0 < t) (hw : ∀ v ∈ W, 0 < w v) :
    mean W w t (fun X => okay H X * Fragments.price w (live H X)) =
      mean W w t (multi H w t) := by
  apply Eq.trans _ (move hb w t (fun F => ∏ v ∈ F, factor w t v))
  apply same _ w t
  intro X _
  congr 1
  unfold Fragments.price
  apply sum_congr rfl
  intro F hf
  obtain ⟨E,he,rfl⟩ := (lives hf).1
  rw [line,←prod_mul_distrib]
  exact prod_congr rfl fun v hv =>
    (mul_div_cancel₀ _ (factor_pos ht (hw _ ((hb _ he).2 (mem_sdiff.mp hv).1))).ne').symm

omit [DecidableEq V] in
theorem first_degree (ht : 0 < t) (hv : 0 < w v) :
    0 ≤ factor w t v ∧ factor w t v ≤ 1/t := by
  have he := factor_pos ht hv
  rw [factor,div_le_div_iff₀ he ht]
  exact ⟨by positivity,by unfold odds;linarith [Real.add_one_le_exp (t*w v)]⟩

theorem polynomial (hr : ranked H W d) (ht : 0 < t) (hw : ∀ v ∈ W, 0 < w v) (hz : Z ⊆ W) :
    multi H w t Z ≤ Real.exp (d/t)*gradient H w t Z := by
  have hp (v) (hv : v ∈ core H Z) :=
    first_degree ht (hw v (hz (mem_filter.mp hv).1))
  have hn : 0 ≤ gradient H w t Z := sum_nonneg fun v hv => (hp v hv).1
  have hh : gradient H w t Z ≤ d/t := by
    refine (sum_le_sum (s:=core H Z) fun v hv => (hp v hv).2).trans ?_
    rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (size_core hr Z)) ht.le
  have he : 1 + multi H w t Z ≤ Real.exp (gradient H w t Z) := by
    rw [multi,gradient,Real.exp_sum]
    have hb := add_sum_erase (core H Z).powerset
      (fun F => ∏ v ∈ F, factor w t v) (by simp : ∅ ∈ (core H Z).powerset)
    rw [prod_empty,←prod_one_add] at hb
    rw [hb]
    exact prod_le_prod (fun v hv => by linarith [(hp v hv).1])
      (fun v _ => by linarith [Real.add_one_le_exp (factor w t v)])
  have hu := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg (gradient H w t Z))
    (Real.exp_pos (gradient H w t Z)).le
  rw [←Real.exp_add,neg_add_cancel,Real.exp_zero] at hu
  linarith [mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hh) hn]

end
end Flagship.Containers.Routing.Profile
