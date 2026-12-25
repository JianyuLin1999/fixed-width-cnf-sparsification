import EdgeOutside
import EdgeNeighbors
import DyadExpect

/-!
# The speed at an exposed instance is at least the proposed derivative
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T : ℝ}

def charge (H : Graph V) (W : Finset V) (w : V → ℝ) (t θ : ℝ) (C : Finset V) :=
  (2+rate t 1)*(∑ i ∈ C, w i) + (1-θ)*localGap H W w t C + θ*globalGap H W w t C

theorem charge_mean (hr : ranked H W 2) (hw : ∀ v, 0 < w v) (ht : 0 < t)
    (h : Exposed H W w t (rebate t)) (hθ : θ ∈ Set.Icc (0:ℝ) 1) :
    mean W w t (fun X => okay H X * charge H W w t θ (blocked H W X)) ≤
      (2+rate t 1) * paid H W w t w := by
  have ho := no_loops hr.base hw ht (rebate_pos ht) (rebate_le ht.le) h
  let B := fun X => okay H X * ∑ i ∈ blocked H W X, w i
  let L := fun X => okay H X * localGap H W w t (blocked H W X)
  let A := fun X => okay H X * globalGap H W w t (blocked H W X)
  refine le_trans (b:=mean W w t (fun X =>
    (2+rate t 1)*B X + (1-θ)*L X + θ*A X)) (mean_congr ?_).le ?_
  · intro X _
    unfold charge B L A
    ring
  rw [mean_add,mean_add,Profile.times,Profile.times,Profile.times]
  have hl : mean W w t L ≤ 0 := local_mean hr ho hw ht
  have ha : mean W w t A ≤ 0 := global_mean hw ht h
  have hb : mean W w t B = paid H W w t w := paid_sum H W w t w
  rw [hb]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hθ.2) hl,
    mul_nonpos_of_nonneg_of_nonpos hθ.1 ha]

theorem mean_charge (hr : ranked H W 2) (hw : ∀ v, 0 < w v) (ht : 0 < t)
    (hc : Costly H w T) (h : Exposed H W w t (rebate t)) :
    (2*T) * survive H W w t ≤ (2+rate t 1) * paid H W w t w := by
  have ho := no_loops hr.base hw ht (rebate_pos ht) (rebate_le ht.le) h
  obtain ⟨θ,hθ,he⟩ := cost_bound hr ho hw hc ht (fun _ hi => degree_log hr.base hw ht h hi)
  refine le_trans ?_ (charge_mean hr hw ht h hθ)
  rw [survive,←Profile.times]
  apply Profile.monotone ht.le (fun i _ => (hw i).le)
  intro X _
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (he _ (block_sub H W X)) (ok_nn H X)

theorem curve_d (ht : 0 < t) :
    HasDerivAt (fun s => s - rebate s) (2/(2+rate t 1)) t := by
  have h₁ := safe_den ht.le
  have h₂ := den ht
  have h₃ : 0 < 2 + rate t 1 := by linarith [rate_pos ht zero_le_one]
  apply ((hasDerivAt_id' t).sub (rebate_d ht.le)).congr_deriv
  rw [eq_div_iff h₃.ne',rates ht one_pos,mul_one]
  field_simp
  ring

theorem pressure (hr : ranked H W 2) (hw : ∀ v, 0 < w v) (ht : 0 < t)
    (hc : Costly H w T) (h : Exposed H W w t (rebate t)) :
    2/(2+rate t 1)*T ≤ speed H W w t := by
  have hp := (Profile.safe hr.base ht.le (fun v _ => hw v)).1
  have h₁ : 0 < 2 + rate t 1 := by linarith [rate_pos ht zero_le_one]
  rw [speed_eq hr.base ht hw,le_div_iff₀ hp,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_le_iff₀ h₁,mul_comm (paid _ _ _ _ _)]
  exact mean_charge hr hw ht hc h

end
end Flagship.Containers.Routing.Precision.Dyad.Exact
