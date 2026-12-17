import PackingUniform

/-!
# Balancing the packing cost and heavy-edge loss
-/
namespace Typical.Packing
open Finset Face Signal Escape Moments Extensions Induced Filter
open scoped Classical Topology
noncomputable section
variable {n k j m : ℕ} {A B C γ η : ℝ}

def Room (k : ℕ) (A : ℝ) : Prop := 3 ≤ k ∨ A < Real.log 2

theorem Room.slack (h : Room k A) : ∃ η : ℝ, 0 < η ∧ Room k (A+η) := by
  rcases h with h|h
  · exact ⟨1,one_pos,Or.inl h⟩
  exact ⟨(Real.log 2-A)/2,by linarith,Or.inr (by linarith)⟩

theorem graph_log (hn : 0 < n) : Real.log 2 * scale 2 n = Real.log n := by
  have h := scale_power (by decide : 2 ≤ 2) hn
  norm_num [logCoeff] at h
  rw [h]
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  field_simp

theorem room_log (hk : 2 ≤ k) (h : Room k A) :
    ∀ᶠ n in atTop, A*scale k n ≤ Real.log (n:ℝ) := by
  by_cases hk' : 3 ≤ k
  · filter_upwards [(scale_top hk).eventually_ge_atTop 1,
      (scale_top hk).eventually_ge_atTop (logCoeff k*A),
      eventually_gt_atTop (0:ℕ)] with n hr ha hn
    apply le_of_mul_le_mul_left _ (logCoeff_pos k)
    rw [← scale_power hk hn,← mul_assoc]
    apply (mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ scale k n)).trans
    rw [← pow_two]
    exact pow_le_pow_right₀ hr (by omega)
  have hh := Or.resolve_left h hk'
  have h2 : k = 2 := by omega
  subst k
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (scale_top (by decide : 2 ≤ 2)).eventually_ge_atTop 0] with n hn hr
  rw [← graph_log hn]
  exact mul_le_mul_of_nonneg_right hh.le hr

theorem room_exp (hk : 2 ≤ k) (h : Room k A) (B : ℝ) (d : ℕ) :
    ∀ᶠ n in atTop, B*scale k n ^ d * Real.exp (A*scale k n) ≤ (n:ℝ) := by
  obtain ⟨v,hv,hv'⟩ := h.slack
  filter_upwards [margin hk hv B d, room_log hk hv',eventually_gt_atTop (0:ℕ)] with
    n hp hx hn
  apply (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans
  rw [← Real.exp_add,← add_mul,add_comm v]
  exact (Real.exp_le_exp.mpr hx).trans_eq (Real.exp_log (by positivity))

theorem choose_budget (hj : (j:ℝ) ≤ 2*scale k n) :
    (j.choose k:ℝ) ≤ 2^k * scale k n ^ k := by
  rw [← mul_pow]
  exact le_trans (by exact_mod_cast Nat.choose_le_pow j k)
    (pow_le_pow_left₀ (by positivity) hj k)

theorem core_budget (hk : 2 ≤ k) (h : Room k (A+η)) (m : ℕ) :
    ∀ᶠ n in atTop, ∀ j : ℕ, (j:ℝ) ≤ 2*scale k n →
      (budget n k m:ℝ)*(j.choose k:ℝ)^2*Real.exp (η*scale k n) ≤
        price A (scale k n)*ideal n k 0 k/2 := by
  let c := ((k:ℝ)+1)*m+1
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [room_exp hk h (4*c*(2^k)^2*k.factorial) (k*2),
    eventually_ge_atTop 1] with n he hn j hj
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul (budget_le hk hn m) (pow_le_pow_left₀ (by positivity) (choose_budget hj) 2)
      (by positivity) (by positivity)) (Real.exp_pos _).le).trans
  rw [ideal,volume_root (by omega : 0 < k),Nat.choose_self,pow_one,price,Real.exp_neg]
  have hf : (0:ℝ) < k.factorial := by positivity
  have hq := mul_le_mul_of_nonneg_right he (show 0 ≤ (n:ℝ)^(k-1) by positivity)
  rw [pow_mul,add_mul,Real.exp_add,← pow_succ',Nat.sub_add_cancel (by omega : 0 < k)] at hq
  unfold c at hq
  field_simp
  rw [mul_comm A (scale k n)] at hq
  linarith

theorem limit_budget (hk : 2 ≤ k) (h : Room k (A+η)) (m : ℕ) :
    ∀ᶠ n in atTop, ∀ j : ℕ, k ≤ j → (j:ℝ) ≤ 2*scale k n →
      (budget n k m:ℝ)*j.choose k*(Real.exp (η*scale k n)*ideal n k k (j-k)) ≤
        price A (scale k n)*ideal n k 0 j/2 := by
  filter_upwards [core_budget hk h m,eventually_gt_atTop (0:ℕ)] with n he hn j hj hj'
  have hs := ideal_split n k k (j-k)
  rw [Nat.add_sub_of_le hj] at hs
  apply le_of_mul_le_mul_right _ (show 0 < (j.choose k:ℝ) by exact_mod_cast Nat.choose_pos hj)
  apply le_trans _ (le_of_eq (show (price A (scale k n)*ideal n k 0 k/2)*ideal n k k (j-k) =
      price A (scale k n)*ideal n k 0 j/2*(j.choose k:ℝ) by
    rw [show ∀ a b c : ℝ, a*b/2*c = a*(b*c)/2 by intros;ring,hs];ring))
  apply le_trans _ (mul_le_mul_of_nonneg_right (he j hj') (ideal_pos hn _ _ _).le)
  exact le_of_eq (by ring)

end
end Typical.Packing
