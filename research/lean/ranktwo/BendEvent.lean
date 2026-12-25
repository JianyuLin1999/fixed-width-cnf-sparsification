import BendTwo

/-!
# Mass of witnesses of adjacent blocked points
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T K ε η μ τ : ℝ}

variable {l r : V}

def evidence (K : ℝ) := exp (-(8*K^2)) * ((1/K)^2/2)

theorem evidence_pos (hK : 0 < K) : 0 < evidence K := by unfold evidence; positivity

def witness (H : Graph V) (w : V → ℝ) (l r : V) :=
  (if l = r then w l else 0) +
  (if ({l,r} : Finset V) ∈ H then 0 else w l*w r)

theorem line_two (hw : ∀ v, 0 < w v) (ht : 1/K ≤ t) (hK : 1 ≤ K)
    (l r : V) :
    ((1/K)^2/2)*((if l = r then w l else 0) + w l*w r) ≤ Profile.line w t {l,r} := by
  have hk : 0 < K := by linarith
  have ha : 0 < 1/K := by positivity
  have hb : 1/K ≤ 1 := (div_le_one hk).mpr hK
  have ht' := ha.trans_le ht
  by_cases h : l = r
  · subst r
    simp only [if_true,insert_eq_of_mem (mem_singleton_self l),Profile.line,prod_singleton,odds]
    have h₁ := mul_le_mul_of_nonneg_right (show (1/K)^2/2 ≤ t by nlinarith) (hw l).le
    have h₂ := mul_le_mul_of_nonneg_right
      (show (1/K)^2 ≤ t^2 by nlinarith) (sq_nonneg (w l))
    linarith only [h₁,h₂,exp_two (mul_pos ht' (hw l)).le]
  rw [if_neg h,zero_add,Profile.line,prod_pair h]
  have hx (v : V) : 1/K*w v ≤ odds (t*w v) := by
    refine (mul_le_mul_of_nonneg_right ht (hw v).le).trans ?_
    unfold odds
    linarith [add_one_le_exp (t*w v)]
  have hh := mul_le_mul (hx l) (hx r) (mul_pos ha (hw r)).le (factor_pos ht' (hw l)).le
  linarith only [hh,mul_pos (mul_pos ha (hw l)) (mul_pos ha (hw r))]

theorem witness_cost (hr : ranked H W 2) (ho : Loopless H) (hw : ∀ i, 0 < w i)
    (hd : ∀ v ∈ W, deg H W w v ≤ 2*K) (ht : 1/K ≤ t) (ht' : t ≤ K) (hK : 1 ≤ K)
    (hi : i ∈ W) (hj : j ∈ W) (hl : l ∈ adj H W i) (hu : r ∈ adj H W j) :
    evidence K * survive H W w t * witness H w l r ≤
      mean W w t (traceOn H (hood H W i j) {l,r}) := by
  have hk : 0 < K := by linarith
  have hp := lt_of_lt_of_le (show 0 < 1/K by positivity) ht
  by_cases h : ({l,r} : Finset V) ∈ H
  · have hn : l ≠ r := by rintro rfl; exact ho l (by simpa using h)
    rw [witness,if_neg hn,if_pos h,add_zero,mul_zero,←Profile.fixed W w t 0]
    exact Profile.monotone hp.le (fun v _ => (hw v).le) fun _ _ => trace_nn _ _ _ _
  rw [witness,if_neg h,evidence]
  refine le_trans ?_ (forced_pair hr ho hw hd hp ht' hi hj hl hu h)
  have hs := (Profile.safe hr.base hp.le (fun i _ => hw i)).1
  linarith only [mul_le_mul_of_nonneg_left (line_two hw ht hK l r)
    (mul_pos (exp_pos (-(8*K^2))) hs).le]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
