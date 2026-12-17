import BoxComplete

/-!
# The last line sweep has arbitrarily small normalized cost
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
open Real


theorem line_length {P : ℝ} (hA : 0 < P) (hp : 0 < p)
    (hh : 2*p*(P+1) ≤ 1/4) (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∃ n : ℕ, 1 ≤ n ∧ P*L ≤ n ∧ exp (-(p^2/2)*n) * n ≤ 1 ∧
      (n:ℝ) ≤ exp (δ/2*L) ∧ exp (2*p*n) + n ≤ exp (1/2*L) := by
  filter_upwards [dominate 1 (show 0 < δ/2 by positivity) (P+1),
    dominate 0 (show (1:ℝ)/4 < 1/2 by norm_num) 2,
    dominate 1 (show (0:ℝ) < 1/2 by norm_num) (2*(P+1)),
    dominate 1 (show -(p^2/2)*P < 0 by exact mul_neg_of_neg_of_pos (by simp; positivity) hA)
      (P+1),eventually_ge_atTop (1:ℝ)] with L ht h₁ h₂ h₃ hl
  have hl' : 0 < L := by linarith
  let n := ⌈P*L⌉₊
  have hn : P*L ≤ n := Nat.le_ceil _
  have hn' : (n:ℝ) ≤ (P+1)*L := by
    unfold n
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ P*L)]
  simp only [pow_zero,pow_one,zero_mul,exp_zero,mul_one] at ht h₁ h₂ h₃
  refine ⟨n,Nat.ceil_pos.mpr (by positivity),hn,?_,hn'.trans ht,?_⟩
  · have hu := mul_le_mul_of_nonpos_left hn (show -(p^2/2) ≤ 0 by simp; positivity)
    rw [mul_comm]
    exact (mul_le_mul hn' (exp_le_exp.mpr (hu.trans_eq (mul_assoc _ _ _).symm))
      (exp_pos _).le (by positivity)).trans h₃
  have he : 2*p*n ≤ 1/4*L := by
    linarith [mul_le_mul_of_nonneg_left hn' (by positivity : 0 ≤ 2*p),
      mul_le_mul_of_nonneg_right hh hl'.le]
  linarith [exp_le_exp.mpr he]

variable [Fintype J] [DecidableEq J]

def Efficient (J : Type) [Fintype J] [DecidableEq J] (t : State) (P : ℝ) :=
  ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ δ : ℝ, 0 < δ →
    ∀ᶠ L : ℝ in atTop, Finish J t L δ r P

theorem efficient (hk : 1 ≤ Fintype.card J) (t : State) (he : 0 < ε) :
    Efficient J t (t.potential+ε) := by
  have hk' : (0:ℝ) < Fintype.card J := by exact_mod_cast hk
  let A := 2 * Fintype.card J / (ε/2)
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨p,hp,hp'⟩ := exists_between (show (0:ℝ) < min 1 (1/4/(2*(A+1))) by positivity)
  rw [lt_min_iff,lt_div_iff₀ (by positivity)] at hp'
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min t.red_pos
    (show (0:ℝ) < p^2/2/exp 1 by positivity))
  rw [lt_min_iff,lt_div_iff₀ (exp_pos _)] at ha'
  let z : State := ⟨a,t.a,ha,t.white_pos,by linarith [t.total,ha'.1]⟩
  have h : Achievable J t z (t.potential+ε/2) := by
    refine (path (t:=t) (z:=z) hk rfl ha'.1 (half_pos he)).more ?_
    have hu : t.p-z.p ≤ 1 := by linarith [t.white_pos,z.red_pos,t.total]
    linarith [z.ppos,mul_le_mul_of_nonneg_right hu he.le]
  obtain ⟨α,ha,hα,h⟩ := h
  obtain ⟨σ,hs,hs'⟩ := exists_between (max_lt hα (show (1:ℝ)/2 < 1 by norm_num))
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hk
  refine ⟨σ,ha.trans ((le_max_left _ _).trans_lt hs),hs',fun δ hd => ?_⟩
  filter_upwards [h (δ/2) (half_pos hd),line_length hA hp (by linarith [hp'.2]) hd,
    dominate 0 ((le_max_left _ _).trans_lt hs) 2,
    dominate 0 ((le_max_right _ _).trans_lt hs) 2,eventually_gt_atTop (0:ℝ)]
      with L hL hn h₁ h₂ hl
  obtain ⟨n,hn,hc,hv,hu,hb⟩ := hn
  rw [show t.potential+ε = t.potential+ε/2 + ε/2 by ring]
  refine finish_line (p:=p) i hL ha'.2.le hp hp'.1.le hn hv ?_ hu hb ?_
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    unfold A at hc
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hc
    linarith
  simp only [pow_zero,mul_one] at h₁ h₂
  linarith

end
end Typical.Boxes
