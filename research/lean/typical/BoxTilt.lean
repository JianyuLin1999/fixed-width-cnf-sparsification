import BoxProduct

/-!
# Truncated tilting on an arbitrary finite set
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype I] [Fintype J]


namespace Law

def tilt (μ : Law X) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (ht : μ.E w = 1) : Law X :=
  ⟨fun x => μ.mass x*w x,fun _ => mul_nonneg (μ.nn _) (hw _),ht⟩

variable [DecidableEq I]

theorem change (μ : Law X) (s : Finset I) (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (ht : μ.E w = 1) (g : (I → X) → ℝ) :
    (μ.iid I).E (fun x => (∏ i ∈ s, w (x i))*g x) =
    (pi fun i => if i ∈ s then μ.tilt w hw ht else μ).E g := by
  unfold E
  refine sum_congr rfl (fun x _ => ?_)
  have he : (∏ i, (if i ∈ s then μ.tilt w hw ht else μ).mass (x i)) =
      (∏ i, μ.mass (x i)) * (∏ i ∈ s, w (x i)) := by
    trans ∏ i, μ.mass (x i) * (if i ∈ s then w (x i) else 1)
    · exact prod_congr rfl (fun i _ => by by_cases hi : i ∈ s <;> simp [hi,tilt])
    rw [Finset.prod_mul_distrib]
    simp
  simp only [iid,pi,he,mul_assoc]

theorem variance (μ : I → Law X) (s : Finset I) (P : X → Prop)
    (hm : ∀ i ∈ s, (μ i).E (fun z => flag (P z)) = θ) :
    (pi μ).E (fun x => ((∑ i ∈ s, flag (P (x i))) - θ * s.card)^2) ≤ s.card := by
  let f := fun u => flag (P u) - θ
  have he : ∀ x : I → X, ((∑ i ∈ s, flag (P (x i))) - θ * s.card)^2 =
      ∑ i ∈ s, ∑ j ∈ s, f (x i) * f (x j) := by
    intro x
    simp [f,←mul_sum,←sum_mul,sum_sub_distrib,sq,mul_comm θ]
  simp_rw [he]
  rw [Law.sum _ _ (fun i (x:I → X) => ∑ j ∈ s, f (x i) * f (x j))]
  trans ∑ _i ∈ s, (1:ℝ)
  · apply sum_le_sum
    intro i hi
    rw [Law.sum _ _ (fun j (x:I → X) => f (x i) * f (x j)),sum_eq_single_of_mem i hi]
    · rw [one μ i (fun u => f u * f u)]
      have hh : ∀ u, f u * f u = flag (P u) - 2*θ*flag (P u) + θ^2 := by
        intro u
        have := flag_sq (P u)
        unfold f
        nlinarith
      simp_rw [hh]
      rw [plus,minus,Law.mul,hm i hi,const]
      nlinarith [sq_nonneg (θ-1/2)]
    intro j _ hji
    rw [two μ (Ne.symm hji)]
    have hf : (μ i).E f = 0 := by unfold f;rw [minus,hm i hi,const,sub_self]
    rw [hf,zero_mul]
  simp

theorem tail_loss (μ : I → Law X) (s : Finset I) (P : X → Prop)
    (hm : ∀ i ∈ s, (μ i).E (fun z => flag (P z)) = θ)
    (hp : 0 < η) (hs : 1 ≤ η^3 * s.card) :
    (θ-η) * s.card ≤ (pi μ).E (fun x =>
      let r := ∑ i ∈ s, flag (P (x i))
      flag (r ≤ (θ+η)*s.card) * r) := by
  let r := fun x : I → X => ∑ i ∈ s, flag (P (x i))
  have hd : (0:ℝ) < s.card := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hp.le 3) h]
  have hr : (pi μ).E r = θ * s.card := by
    rw [Law.sum _ _ (fun i (x:I → X) => flag (P (x i)))]
    trans ∑ _i ∈ s, θ
    · exact sum_congr rfl (fun i hi => (one μ i (fun v => flag (P v))).trans (hm i hi))
    simp [mul_comm]
  change _ ≤ (pi μ).E (fun x => flag (r x ≤ (θ+η)*s.card)*r x)
  have hl : (pi μ).E (fun x => r x - flag (r x ≤ (θ+η)*s.card)*r x) * (η^2 * s.card) ≤
      (s.card:ℝ) := by
    rw [←mul']
    refine le_trans ((pi μ).mono ?_) (variance μ s P hm)
    intro x
    by_cases hx : r x ≤ (θ+η)*s.card
    · rw [yes hx,one_mul,sub_self,zero_mul];exact sq_nonneg _
    have hb : r x ≤ s.card := by
      unfold r
      simpa using (sum_le_sum (s:=s) (f:=fun i => flag (P (x i))) (g:=fun _ => (1:ℝ))
        (fun i _ => by unfold flag;split <;>norm_num))
    rw [no hx,zero_mul,sub_zero]
    change _ ≤ (r x - θ * s.card)^2
    calc
      _ ≤ (s.card:ℝ)*(η^2*s.card) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = (η*s.card)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [minus,hr] at hl
  have hh := mul_le_mul_of_nonneg_right hs hd.le
  apply le_of_mul_le_mul_right _ (show 0 < η^2*s.card by positivity)
  nlinarith

end Law

end
end Typical.Boxes
