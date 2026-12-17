import BarrierCapped

/-!
# Matching cost up to absolute factors for the uniform average method
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}

theorem good_step (hk : s < k) (hs : k ≤ 2*s) (hj : j*(k-s-1) ≤ k) (hm : 3*M ≤ 2^j*k)
    (hv : 4096*q ≤ p) (hu : p ≤ 1) (ht : 3*p/4 ≤ t) (hw : t ≤ p)
    (hq : 0 < q) (hM : 2*q*n ≤ M) :
    Transition n k s p q t (1024*q) M := by
  have hp : 0 < p := by linarith
  refine ⟨hk,hs,hp,hu,ht,hw,hq,by linarith,by linarith,hM,?_⟩
  intro U H _ _ hr _ _
  apply (average hp ht hw hu hq hv le_rfl hs hr hj hm).trans
  apply mul_le_mul_of_nonneg_right
  · have h₀ : (1/2:ℝ)^k ≤ (1/2:ℝ)^1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  · rw [←law_const U (1024*q) 0]
    apply law_mono (by positivity)
    intro X _
    exact mul_nonneg (val_nn (by linarith) (by positivity) _ _ _)
      (loss_nn (by positivity) (by linarith) _ _ _)

theorem plan_schedule (plan : Expansion.Plan (3*M) k i)
    (hv : 4096*q ≤ p) (hu : p ≤ 1) (hq : 0 < q) (hM : 2*q*n ≤ M) :
    Schedule n p q M k (i*(1024*q)) := by
  induction plan with
  | first => simpa using Schedule.first (n:=n) (p:=p) (q:=q) (M:=M)
  | stride _ hk hs hj hm ih =>
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact Schedule.stride ih (good_step hk hs hj hm hv hu le_rfl (by linarith) hq hM)

theorem constructive (hh : 1 ≤ h) (hd : q*n ≤ (2:ℝ)^(l+1)) (hq : 0 < q)
    (hp : 4096*(stageCost (l+5) h:ℝ)*q ≤ p) (hu : p ≤ 1) :
    ∃ k x, 2^h ≤ k ∧ Schedule n p q (4*q*n) k x ∧ x ≤ p/4 ∧
      x ≤ 6144*q*stageCost l h := by
  have hl : (1:ℝ) ≤ stageCost (l+5) h := by exact_mod_cast hh.trans (count_low _ _)
  have hv : 4096*q ≤ p := by linarith [mul_le_mul_of_nonneg_right hl hq.le]
  have hm : 3*(4*q*n) ≤ (2:ℝ)^(l+5) := by
    rw [pow_add] at hd ⊢
    nlinarith
  obtain ⟨k,hk,hk'⟩ := priced_plan hm h
  have hy : 2*q*n ≤ 4*q*n := by nlinarith [(Nat.cast_nonneg (α:=ℝ) n)]
  refine ⟨k,_,hk,plan_schedule hk' hv hu hq hy,by linarith,?_⟩
  have ht : (stageCost (l+5) h:ℝ) ≤ 6*stageCost l h := by exact_mod_cast add_shift l h 5
  linarith [mul_le_mul_of_nonneg_right ht hq.le]

theorem budget (hs : Schedule n p q M k x) (hd : (2:ℝ)^l ≤ q*n)
    (hk : 2^h ≤ k) (hp : x ≤ p/4) (hq : 0 < q) :
    (stageCost l h:ℝ) ≤ 180*(p/q) := by
  have hc := lower_schedule hs hd hk
  linarith [div_le_div_of_nonneg_right hp hq.le, show p/4/q=p/q/4 by ring]

end
end Flagship.Containers.Routing.RatioBound.Barrier
