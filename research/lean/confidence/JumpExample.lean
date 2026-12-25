import JumpScore

/-!
# A weighted example with a single moving column
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Onset
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable {L R S₀ : Finset I} {i₀ j₀ : I} {u : I → ℝ} {f g : Finset I → ℝ}
theorem gap_eq (hm : 1 ≤ m) (T : ℝ) :
    gapAt m T = m*(theta m-T) := by
  have hp : (m:ℝ) ≠ 0 := by positivity
  unfold gapAt theta
  field_simp

theorem theta_half (hm : 2 ≤ m) : theta m ≤ 3/2 := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hh : 1/(m:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) h
  unfold theta
  linarith

theorem Zone.interior (h : Zone m δ) (hm : 2 ≤ m) : 1 < theta m-δ := by
  have h₁ : δ < 1/(m:ℝ) := (lt_div_iff₀ (by positivity)).mpr
    (by linarith only [h.pos,h.sum])
  unfold theta
  linarith

def modelWeight (m : ℕ) (T : ℝ) (v : Bool × Fin (m+1)) : ℝ :=
  if v.1 then 1 else T-1 + if v.2 = 0 then gapAt m T else 0

theorem model_total (m : ℕ) (T : ℝ) : ∑ j, modelWeight m T (false,j) = T := by
  simp only [modelWeight,Bool.false_eq_true,if_false,sum_add_distrib,sum_ite_eq',
    mem_univ,if_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ,gapAt]
  ring

theorem model_bounds (h : Zone m δ) (hm : 2 ≤ m) (hl : theta m-δ ≤ T) (hu : T ≤ theta m)
    (i : Fin (m+1)) :
    T-1 ≤ modelWeight m T (false,i) ∧ modelWeight m T (false,i) ≤ 3/4 := by
  have h₁ : 0 ≤ gapAt m T := by
    rw [gap_eq (by omega)]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hu)
  have h₂ : gapAt m T ≤ 1/1000 := by
    rw [gap_eq (by omega)]
    linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) m),h.sum,h.pos]
  simp only [modelWeight,Bool.false_eq_true,if_false]
  split <;> constructor <;> linarith only [h₁,h₂,hu,theta_half hm]

theorem model_pos (h : Zone m δ) (hm : 2 ≤ m) (hl : theta m-δ ≤ T) (hu : T ≤ theta m)
    (z : Bool × Fin (m+1)) : 0 < modelWeight m T z := by
  rcases z with ⟨b,i⟩
  cases b
  · exact (sub_pos.mpr ((h.interior hm).trans_le hl)).trans_le (model_bounds h hm hl hu _).1
  exact zero_lt_one

theorem model_cost (h : Zone m δ) (hm : 2 ≤ m) (hl : theta m-δ ≤ T) (hu : T ≤ theta m) :
    Costly (teeth (m+1)) (modelWeight m T) T := by
  exact marker_cost (model_pos h hm hl hu) (fun _ => rfl)
    (fun i => (model_bounds h hm hl hu i).2.trans (by norm_num))
    (fun i => by linarith [(model_bounds h hm hl hu i).1]) (model_total _ _).ge

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
