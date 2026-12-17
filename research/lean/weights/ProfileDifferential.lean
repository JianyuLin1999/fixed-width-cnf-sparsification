import ProfileMoment

/-!
# Bounding the logarithmic derivative by the price of a cover
-/
namespace Flagship.Containers.Routing.Profile
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}

def survive (H : Graph V) (W : Finset V) (w : V → ℝ) (t : ℝ) :=
  mean W w t (okay H)
def Dloss (H : Graph V) (W : Finset V) (w : V → ℝ) (t : ℝ) :=
  -Real.log (survive H W w t)

omit [DecidableEq V] in
theorem safe (hb : Based H W) (ht : 0 ≤ t) (hw : ∀ v ∈ W, 0 < w v) :
    0 < survive H W w t ∧ 0 ≤ Dloss H W w t := by
  have h₁ : 0 < survive H W w t := by
    refine mul_pos (Real.exp_pos _) (sum_pos' ?_ ?_)
    · intro X hx
      have hh := line_nn ht (fun v hv => (hw v hv).le) (mem_powerset.mp hx)
      unfold okay;split <;> simp [hh]
    · refine ⟨∅,by simp,?_⟩
      simp [line,okay,hb.empty_ok]
  have h₂ : survive H W w t ≤ 1 := by
    apply le_trans _ (fixed W w t 1).le
    exact monotone ht (fun _ h => (hw _ h).le)
      (fun X _ => by unfold okay;split <;> norm_num)
  exact ⟨h₁,neg_nonneg.mpr (Real.log_nonpos h₁.le h₂)⟩

def speed (H : Graph V) (W : Finset V) (w : V → ℝ) (t : ℝ) :=
  mean W w t (gradient H w t) / survive H W w t

theorem derivative (hb : Based H W) (ht : 0 < t) (hw : ∀ v ∈ W, 0 < w v) :
    HasDerivAt (Dloss H W w) (speed H W w t) t := by
  refine ((rate W w t (okay H)).log (safe hb ht.le hw).1.ne').neg.congr_deriv ?_
  rw [←neg_div,velocity hb ht hw];rfl

theorem derivative_cover (hr : ranked H W d) (ht : 0 < t) (hw : ∀ v ∈ W, 0 < w v) :
    ∃ G, Covers G H ∧ Real.exp (-(d/t))*Fragments.price w G ≤ speed H W w t := by
  obtain ⟨X,hx,hmin⟩ := exists_min_image (W.powerset.filter (Legal H))
    (fun X => Fragments.price w (live H X))
    ⟨∅,mem_filter.mpr ⟨by simp,hr.base.empty_ok⟩⟩
  refine ⟨_,Pivotal.residual_cover (mem_filter.mp hx).2,?_⟩
  have h₁ := monotone ht.le (fun v hv => (hw v hv).le) (fun X hz => polynomial hr ht hw hz)
  rw [←weighted hr.base ht hw,times] at h₁
  have h₂ : Fragments.price w (live H X)* survive H W w t ≤
      Real.exp (d/t)*mean W w t (gradient H w t) := by
    apply le_trans _ h₁
    rw [survive,←times]
    apply monotone ht.le (fun _ h => (hw _ h).le)
    intro Y hy
    by_cases hl : Legal H Y
    · simpa only [okay,if_pos hl,mul_one,one_mul] using
        hmin Y (mem_filter.mpr ⟨mem_powerset.mpr hy,hl⟩)
    · simp [okay,hl]
  rw [speed,le_div_iff₀ (safe hr.base ht.le hw).1,Real.exp_neg,mul_assoc,
    inv_mul_le_iff₀ (Real.exp_pos _)]
  exact h₂

end
end Flagship.Containers.Routing.Profile
