import ProxyUnion

/-!
# Simultaneous control of all marginals by one quadratic statistic

The statistic avoids taking a union bound over sets of active labels.
-/
namespace Robust
open Finset
open scoped Classical
noncomputable section
variable {E X Y L R : Type} [DecidableEq E]
  {P : Side X L} {Q : Side Y R} {f : X → Y → Finset E} {q m a : ℝ}

def target (P : Side X L) (Q : Side Y R) (q m : ℝ) :=
  P.norm * Q.norm * survival q m

def energy (P : Side X L) (Q : Side Y R) (f : X → Y → Finset E) (q m : ℝ) (H : Finset E) :=
  P.norm * ∑ x ∈ P.base, number Q.base (f x) H ^ 2 / P.weight q m x

theorem energy_nn (P : Side X L) (Q : Side Y R) (f : X → Y → Finset E)
    (q m : ℝ) (H : Finset E) : 0 ≤ energy P Q f q m H :=
  mul_nonneg P.norm_nn (sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (P.weight_pos _ _ _).le)

theorem target_pos (hp : P.Base m) (hq : Q.Base m) (q : ℝ) :
    0 < target P Q q m :=
  mul_pos (mul_pos hp.norm_pos hq.norm_pos) (Real.exp_pos _)

theorem target_symm (P : Side X L) (Q : Side Y R) (q m : ℝ) :
    target P Q q m = target Q P q m := by rw [target,target,mul_comm P.norm]

omit [DecidableEq E] in
theorem overlap_sum (hq : Q.Regular q m a) (ha : 0 ≤ a) :
    ∑ y ∈ Q.base, ∑ z ∈ Q.base, Q.matchWeight q m y z * Q.weight q m z ≤
      (a*Q.norm)^2 := by
  rw [sum_comm,sq]
  have hn := Q.norm_nn
  refine (sum_le_sum (g:=fun z => a*Q.norm*Q.weight q m z) ?_).trans ?_
  · intro z hz
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hq.moment _ hz) (Q.weight_pos _ _ _).le
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hq.total (by positivity)

variable [Fintype E]

theorem fiber_bound (hp : P.Base m) (hq : Q.Regular q m a)
    (hl : Links P Q f) (h : 0 ≤ q) (ha : 0 ≤ a) {x : X} (hx : x ∈ P.base) :
    ∑ H : Finset E, source q H * (number Q.base (f x) H ^ 2 / P.weight q m x) ≤
      ((survival q m)^2 * (a*Q.norm)^2) * P.weight q m x := by
  simp_rw [← mul_div_assoc]
  rw [← sum_div,div_le_iff₀ (P.weight_pos q m x),second_sum]
  apply (sum_le_sum (fun y hy => sum_le_sum (fun z hz =>
    probability_bound hp hq.toBase hl h hx hy hz))).trans
  have hh := mul_le_mul_of_nonneg_left (overlap_sum hq ha)
    (by positivity : 0 ≤ survival q m ^ 2 * P.weight q m x ^ 2)
  simp_rw [mul_assoc (survival q m ^ 2 * P.weight q m x ^ 2),← mul_sum]
  apply hh.trans
  exact le_of_eq (by ring)

theorem energy_mean (hp : P.Regular q m a) (hq : Q.Regular q m a)
    (hl : Links P Q f) (h : 0 ≤ q) (ha : 0 ≤ a) :
    ∑ H : Finset E, source q H * energy P Q f q m H ≤
      a^3 * target P Q q m ^ 2 := by
  simp only [energy,mul_left_comm (source q _) P.norm,← mul_sum]
  simp_rw [mul_sum P.base]
  rw [sum_comm]
  have hf := sum_le_sum (s:=P.base) fun _ hx => fiber_bound hp.toBase hq hl h ha hx
  rw [← mul_sum] at hf
  have hu := hf.trans (mul_le_mul_of_nonneg_left hp.total (by positivity))
  have hh := mul_le_mul_of_nonneg_left hu P.norm_nn
  unfold target
  apply hh.trans
  exact le_of_eq (by ring)

end
end Robust
