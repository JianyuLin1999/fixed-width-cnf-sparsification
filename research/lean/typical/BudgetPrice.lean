import BudgetEvents
import LayerMoments
import ExactLower
import SharpThreshold

/-!
# Pricing a clause at a given auxiliary budget

The factor of ln(n choose k) lost by charging ordered formula lists
does not appear here. In the dense case the remaining price is
(w-k) log n + w log(1 + min(a,n^k)/n), up to a tunable constant.
-/
namespace Typical.Budget
open Filter Finset Flagship.Projected Flagship.Grouping
open scoped Classical Topology
noncomputable section
variable {n k w p a : ℕ} {δ ε : ℝ}

def charge (n k w a : ℕ) : ℝ :=
  ((w-k:ℕ):ℝ)*Real.log n + w*extra n k a

theorem charge_ge (hn : 0 < n) (k w a : ℕ) : 0 ≤ charge n k w a := by
  have h := Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ n)
  have h' := extra_nonneg n k a
  unfold charge
  positivity

@[simp] theorem same (n k a : ℕ) : charge n k k a = k*extra n k a := by
  simp [charge]

@[simp] theorem none (n k : ℕ) : charge n k k 0 = 0 := by
  simp [extra]

theorem count (hn : 0 < n) (hk : 1 ≤ k) (hw : k ≤ w) (hp : p ≤ n^k)
    (hd : 0 < δ) (hd' : δ ≤ 1) (a : ℕ) :
    ((catalogue n a w p).card:ℝ) ≤ Real.exp
      (δ*(n:ℝ)^k + (p:ℝ)*(fee w δ + charge n k w a)) := by
  have hn' : 0 < Fintype.card (Fin n) := by simpa
  have hp' : p ≤ Fintype.card (Fin n)^k := by simpa
  have h := book_bound hn' hk hw hp' (x:=n) (by exact_mod_cast hn) (by simp) hd hd' a
  rw [Fintype.card_fin,cost_self _ hk,dense_tariff hn,add_assoc] at h
  exact (Nat.cast_le.mpr card_image_le).trans h

def slack (k : ℕ) : ℝ := 2*k.factorial

theorem slack_pos (k : ℕ) : 0 < slack k := by
  have h := Nat.factorial_pos k
  unfold slack
  positivity

theorem choose_size (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^k ≤ slack k*n.choose k := by
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop (2*k^2)] with n ht hd
  have h : (k:ℝ)^2 ≤ 1/2*n := by
    have h₁ : 2*(k:ℝ)^2 ≤ n := by exact_mod_cast hd
    linarith
  have h₂ := Moments.expected_lower hk (hk.trans_le ht) ht h
  rw [Extensions.ideal,Extensions.volume,Moments.expected,zero_add,
    Nat.choose_self,Nat.choose_eq_zero_of_lt hk,Nat.sub_zero,pow_one] at h₂
  have hf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos _
  field_simp at h₂
  unfold slack
  linarith only [h₂]

end
end Typical.Budget
