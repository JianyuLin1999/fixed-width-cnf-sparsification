import ProfileSwap

/-!
# A weighted identity for pivotal vertices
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

def factor (w : V → ℝ) (t : ℝ) (v : V) := w v / odds (t*w v)
def gradient (H : Graph V) (w : V → ℝ) (t : ℝ) (Z : Finset V) :=
  ∑ v ∈ core H Z, factor w t v

omit [DecidableEq V] in
theorem factor_pos (ht : 0 < t) (hv : 0 < w v) : 0 < odds (t*w v) :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))

theorem singles (hb : Based H W) (ht : 0 < t) (hv : 0 < w v) :
    mean W w t (fun X => w v * (okay H X - okay H (insert v X))) =
    mean W w t (fun Z => if v ∈ core H Z then factor w t v else 0) := by
  have he := exchange hb w t {v} (factor w t v)
  have hw : line w t {v} * factor w t v = w v := by
    rw [line,prod_singleton,factor,mul_div_cancel₀ _ (factor_pos ht hv).ne']
  simp only [hw,pointed,singleton_nonempty,true_and,singleton_subset_iff,
    open_one] at he
  rw [mean,mean]
  congr 1
  apply Eq.trans _ (he.trans _)
  · apply sum_congr rfl
    intro X _
    by_cases hh : Legal H (insert v X)
    · simp [okay,hh,hh.mono (subset_insert v X)]
    · by_cases hl : Legal H X <;> simp [okay,hh,hl]
  · simp [mul_ite]

theorem velocity (hb : Based H W) (ht : 0 < t) (hw : ∀ v ∈ W, 0 < w v) :
    -(mean W w t (gen W w (okay H))) = mean W w t (gradient H w t) := by
  have hi (Z : Finset V) (hz : Z ⊆ W) : gradient H w t Z =
      ∑ v ∈ W, if v ∈ core H Z then factor w t v else 0 := by
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (show core H Z ⊆ W from (filter_subset _ _).trans hz)];rfl
  rw [same hi w t]
  simp only [mean,gen,←mul_neg,←sum_neg_distrib,mul_sum,neg_sub]
  rw [sum_comm,sum_comm (s:=W.powerset)]
  have hv := fun v hv => singles hb ht (hw v hv)
  unfold mean at hv
  exact sum_congr rfl fun v h => by simpa only [mul_sum,←sum_neg_distrib,←mul_neg] using hv v h

end
end Flagship.Containers.Routing.Profile
