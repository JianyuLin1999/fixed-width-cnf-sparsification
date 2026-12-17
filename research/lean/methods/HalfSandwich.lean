import HalfRowBound

/-!
# Matching finite bounds on the price of balanced cloned transversals
-/
namespace Flagship.Containers.Routing.Half
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S : Finset V}
variable {q p K x y t a s δ : ℝ} {m k n r : ℕ}


open Real

def slack (m : ℕ) (t : ℝ) := ((m:ℝ) - m*tanh t)/2
def penalty (m r : ℕ) (t : ℝ) :=
  exp (-(r*((1/2:ℝ)*exp (-(m*rate t+2*t*√m)))))
def relaxed (m r : ℕ) (t : ℝ) :=
  slack m t + 3*√m/2 + (m*tanh t/2)*penalty m r t
def strict (m r : ℕ) (t : ℝ) :=
  slack m t - r*(exp (-m*rate t)/(2*t))

theorem universal [Fintype V] (hr : ranked H W r) (hm : 0 < m) (hy : 0 ≤ y)
    (hq : 0 < q) (ht : 0 < t)
    (hb : Fintype.card V * q ≤ n * τ q H)
    (h : q ≤ y*strict m n t) :
    τ q H ≤ mean m H y := by
  refine pay_step hr hm hy hq hb (by positivity) (sharp_debt ht m) (by positivity) ?_
  unfold strict slack at h
  linarith

variable [Fintype V] [Nonempty V]

theorem base_value (V : Type*) [DecidableEq V] [Fintype V] [Nonempty V] :
    τ 1 ({univ} : Graph V) = 1 := by
  let W := (univ : Finset V)
  have hr : ranked {W} W W.card := by simp [ranked,W]
  have he := full_price hr (m:=1) (y:=1) (by norm_num) (by norm_num)
  obtain ⟨G,hg,hc,-⟩ := optimal (transversal_rank W univ_nonempty 1).base 1
  have hl := transversal_heavy (m:=1) (by norm_num) W G (by simpa using hg)
  have hu := singleton_budget (w := fun _ => (1:ℝ)) univ_nonempty
    (mem_univ (Classical.arbitrary V))
  simp only [Nat.cast_one,mul_one] at he
  simp only [Nat.cast_one,div_one] at hl
  rw [hc,he] at hl
  exact le_antisymm hu hl

theorem row_cap (hm : 0 < m) (hy : 0 ≤ y) (ht : 0 < t) :
    mean m ({univ} : Graph V) y ≤ y*relaxed m (Fintype.card V) t := by
  let a := slack m t + √m
  have hz : 0 ≤ tanh t := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_nonneg (sinh_pos_iff.mpr ht).le (cosh_pos t).le
  have hm' : 0 ≤ (m:ℝ)*tanh t/2 := by positivity
  have hp : 0 ≤ (m:ℝ)*tanh t/2*penalty m (Fintype.card V) t :=
    mul_nonneg hm' (exp_pos _).le
  rcases le_or_gt a ((m:ℝ)/2) with ha|ha
  · refine (over_min hm hy ha).trans (mul_le_mul_of_nonneg_left ?_ hy)
    have he : (1-rare m a)^Fintype.card V ≤ penalty m (Fintype.card V) t :=
      (all_rare _ _ _).trans (exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_left (rare_lower hm ht.le) (by positivity))))
    have hu : (m:ℝ)/2-a ≤ m*tanh t/2 := by unfold a slack; linarith [sqrt_nonneg (m:ℝ)]
    have he' := mul_le_mul hu he
      (pow_nonneg (sub_nonneg.mpr (rare_bounds m a).2) _) hm'
    unfold relaxed
    unfold a at *
    linarith
  refine (over_min hm hy (a:=(m:ℝ)/2) le_rfl).trans (mul_le_mul_of_nonneg_left ?_ hy)
  rw [sub_self,zero_mul]
  unfold relaxed
  unfold a at ha
  linarith

theorem price_sandwich (hm : 0 < m) (hy : 0 ≤ y) (ht : 0 < t) :
    let F : Graph V := {univ}
    τ (1/m) (blow F m) = 1 ∧
    (1 ≤ y*strict m (Fintype.card V) t → 1 ≤ mean m F y) ∧
    (1 ≤ mean m F y → 1 ≤ y*relaxed m (Fintype.card V) t) := by
  intro F
  have hr : ranked F univ (Fintype.card V) := by simp [ranked,F]
  have he : τ 1 F = 1 := base_value V
  refine ⟨?_,fun h => ?_,fun h => h.trans (row_cap hm hy ht)⟩
  · rw [full_price hr hm (by positivity),div_mul_cancel₀ _ (by positivity : (m:ℝ) ≠ 0),he]
  · have h₀ : ↑(Fintype.card V) * (1:ℝ) ≤ Fintype.card V * τ 1 F := by rw [he]
    exact he.symm.trans_le (universal hr hm hy (by norm_num) ht h₀ h)

end
end Flagship.Containers.Routing.Half
