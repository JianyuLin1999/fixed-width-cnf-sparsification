import EntropyUpper

/-!
# Exponential concentration of the information of a product input
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype I] [Fintype J]
open Real
variable [DecidableEq I]

namespace Law

variable {μ : Law X}

theorem mgf_centered (f : X → ℝ) (he : μ.E f = 0) (hb : ∀ x, |f x| ≤ c)
    (ht : 0 < t) (hx : t*c ≤ 1) :
    μ.E (fun x => exp (t*f x)) ≤ exp ((t*c)^2) := by
  have hh : ∀ x, exp (t*f x) ≤ (t*c)^2 + 1 + t*f x := by
    intro x
    have hu : |t*f x| ≤ t*c := by
      rw [abs_mul,abs_of_pos ht]
      exact mul_le_mul_of_nonneg_left (hb x) ht.le
    have hq := (abs_le.mp (abs_exp_sub_one_sub_id_le (hu.trans hx))).2
    have h := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs] at h
    linarith
  apply (μ.mono hh).trans
  rw [plus,const,Law.mul,he,mul_zero,add_zero]
  exact add_one_le_exp _

theorem centered_tail (f : X → ℝ) (he : μ.E f = 0) (hb : ∀ x, |f x| ≤ c)
    (ht : 0 < t) (hx : t*c ≤ 1) (hd : t*c^2 ≤ η/2) :
    (μ.iid I).Pr (fun x => η*Fintype.card I < ∑ i, f (x i)) ≤
    exp (-(t*η/2)*Fintype.card I) := by
  have h : (μ.iid I).E (fun x => exp (t*∑ i, f (x i))) ≤
      exp (Fintype.card I * (t*c)^2) := by
    simp only [mul_sum,exp_sum]
    rw [same _ univ (fun x => exp (t*f x)),card_univ,exp_nat_mul]
    exact pow_le_pow_left₀ (μ.pos fun _ => (exp_pos _).le)
      (mgf_centered f he hb ht hx) _
  apply le_of_mul_le_mul_right _ (exp_pos (t*(η*Fintype.card I)))
  rw [Pr,←Law.mul',←exp_add]
  apply le_trans _ (h.trans (exp_le_exp.mpr ?_))
  · apply Law.mono
    intro x
    by_cases he : η*Fintype.card I < ∑ i, f (x i)
    · rw [yes he,one_mul,exp_le_exp]
      exact mul_le_mul_of_nonneg_left he.le ht.le
    rw [no he,zero_mul]
    exact (exp_pos _).le
  linarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ t*Fintype.card I by positivity)]

def Surprise (μ : Law X) (H η : ℝ) :=
  ∃ c : ℝ, 0 < c ∧ ∀ (I : Type) [Fintype I] [DecidableEq I],
    (μ.iid I).Pr (fun x => exp (-(H-η)*Fintype.card I) < (μ.iid I).mass x) ≤
    exp (-c*Fintype.card I)

theorem surprise {H : ℝ} (hm : ∀ x, 0 < μ.mass x)
    (he : μ.E (fun x => log (μ.mass x)) = -H) (hp : 0 < η) : μ.Surprise H η := by
  let f := fun x => log (μ.mass x) + H
  let c := 1 + ∑ x, |f x|
  have hc : 0 < c := by unfold c; positivity
  have hb : ∀ x, |f x| ≤ c := fun x =>
    le_trans (single_le_sum (f:=fun x => |f x|) (fun _ _ => abs_nonneg _) (mem_univ x))
      (le_add_of_nonneg_left zero_le_one)
  obtain ⟨t,ht,h⟩ := exists_between (show (0:ℝ) < min (1/c) (η/2/c^2) by positivity)
  rw [lt_min_iff,lt_div_iff₀ hc,lt_div_iff₀ (by positivity)] at h
  refine ⟨t*η/2,by positivity,fun I _ _ => ?_⟩
  have h0 : μ.E f = 0 := by unfold f;rw [plus,he,const,neg_add_cancel]
  refine le_trans ?_ (centered_tail f h0 hb ht h.1.le h.2.le)
  apply pr_le
  intro x hx
  change exp _ < ∏ i, μ.mass (x i) at hx
  have hh := log_lt_log (exp_pos _) hx
  rw [log_exp,log_prod (fun i _ => (hm _).ne')] at hh
  unfold f
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ]
  linarith

end Law

end
end Typical.Boxes
