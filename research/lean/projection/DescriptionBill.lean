import GlobalDictionary
import JointCharge

/-!
# A single description test for all piece sizes and widths
-/
namespace Robust.Budget
open Finset Filter Scale Typical Typical.Budget Typical.ProjectedDictionary Flagship.Projected Flagship.Grouping
open scoped Classical Topology
noncomputable section
variable {n k w p a : ℕ} {s x b δ : ℝ}

theorem n_le (hx : 1 ≤ x) (hxn : x ≤ n) (k : ℕ) : (n:ℝ) ≤ demand n k x :=
  (le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) n) (one_le_pow₀ (n:=k-1) hx)).trans
    (le_mul_of_one_le_right (by have := zero_lt_one.trans_le hx; positivity) (depth_ge hx hxn))

theorem dense (hk : 2 ≤ k) (hx : 1 ≤ x) (hxn : x ≤ n) :
    demand n k x ≤ (n:ℝ)^k := by
  have hp := zero_lt_one.trans_le hx
  have ht := (one_le_div hp).mpr hxn
  have hr : depth n x ≤ Flagship.Grouping.ratio n k x :=
    (show depth n x ≤ n/x by
      rw [depth]
      linarith only [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le ht)]).trans
      (le_self_pow₀ ht (by omega : k-1 ≠ 0))
  rw [demand,mul_comm,← ratio_cost hx (by omega : 1 ≤ k) n]
  exact mul_le_mul_of_nonneg_right hr (by unfold cost; positivity)

theorem min_price (hn : 0 < n) (hx : 1 ≤ x) (hxn : x ≤ n)
    (hd : 0 < δ) (hd' : δ ≤ 1) (k w a : ℕ) :
    (w:ℝ)*Real.log 2 ≤ tariff n k w a x δ := by
  have h₀ := Real.log_nonneg (ratio_ge hx hxn k)
  have h₁ := charge_ge hn k w a
  unfold tariff
  unfold charge at h₁
  linarith only [h₀,h₁,fee_min hd hd' w]

theorem capped (hn : 0 < n) (hk : 2 ≤ k) (hx : 1 ≤ x) (hxn : x ≤ n)
    (hd : 0 < δ) (hd' : δ ≤ 1/4)
    (h : (p:ℝ)*tariff n k w a x δ ≤ δ*demand n k x) :
    p*w ≤ n^k := by
  have h₀ : δ ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9,hd']
  have h₁ := min_price hn hx hxn hd (hd'.trans (by norm_num)) k w a
  have h₂ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) p)
  have h₃ := mul_le_mul_of_nonneg_left (dense hk hx hxn) hd.le
  have h₄ := mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ (n:ℝ)^k)
  have he : (p:ℝ)*w*Real.log 2 ≤ (n:ℝ)^k*Real.log 2 := by linarith only [h,h₂,h₃,h₄]
  exact_mod_cast le_of_mul_le_mul_right he (hd.trans_le h₀)

def named (n k : ℕ) (x δ : ℝ) (l : Label) : Dictionary n :=
  if k ≤ l.1 ∧ l.2.2*tariff n k l.1 l.2.1 x δ ≤ δ*demand n k x
  then catalogue n l.2.1 l.1 l.2.2 else ∅

def variableBook (n k : ℕ) (x δ : ℝ) := menu n k (named n k x δ)

theorem named_bound (hn : 0 < n) (hk : 2 ≤ k) (hx : 1 ≤ x) (hxn : x ≤ n)
    (hd : 0 < δ) (hd' : δ ≤ 1) (l : Label) (hl : l ∈ choices n k) :
    ((named n k x δ l).card:ℝ) ≤ Real.exp (2*δ*demand n k x) := by
  rcases l with ⟨w,a,p⟩
  unfold named
  split_ifs with h
  · have hu := book_bound (X:=Fin n) (by simpa) (by omega : 1 ≤ k) h.1
      (p:=p) (by simpa using (Typical.Budget.chosen.mp hl).2.2) hx (by simpa) hd hd' a
    rw [Fintype.card_fin] at hu
    refine (Nat.cast_le.mpr card_image_le).trans (hu.trans (Real.exp_le_exp.mpr ?_))
    have h₁ := le_mul_of_one_le_right (by unfold cost; have := zero_lt_one.trans_le hx; positivity :
      0 ≤ δ*cost n k x) (depth_ge hx hxn)
    change k ≤ w ∧ (p:ℝ)*tariff n k w a x δ ≤ _ at h
    unfold demand at *
    linarith only [h₁,h.2]
  simp
  positivity

end
end Robust.Budget
