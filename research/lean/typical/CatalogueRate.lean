import TileCatalogue

/-!
# A uniform first-order catalogue bound at every growing superlinear witness budget
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
open Real Color Flagship.Projected Flagship.Grouping
variable [Fintype J] [DecidableEq J] [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]
variable {w : ℕ} {P : ℝ}

def alphabetPrice (n k w : ℕ) (L : ℝ) := ((w-k:ℕ):ℝ)*log n + w*L

@[simp] theorem same_price (n k : ℕ) (L : ℝ) : alphabetPrice n k k L = k*L := by
  simp [alphabetPrice]

theorem extra_le (hn : 1 ≤ n) (hL : 0 ≤ L)
    (hb : ((min b (n^k):ℕ):ℝ) ≤ (n:ℝ)*exp L) :
    extra n k b ≤ log 2 + L := by
  unfold extra
  have hh := (div_le_iff₀ (show (0:ℝ) < n by exact_mod_cast hn)).mpr
    (hb.trans_eq (mul_comm _ _))
  refine (log_le_log (by positivity) (show 1 + (↑(min b (n^k)):ℝ)/n ≤ 2*exp L by
    linarith [one_le_exp hL])).trans_eq ?_
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp]

theorem scale_words {V P : ℝ}
    (hV : 0 ≤ V) (hP : 0 < P) (he : 0 < ε) (hL : P ≤ L)
    (ht : L ≤ M) (hs : (m:ℝ)*M ≤ P*V)
    (hf : c*P ≤ ε/2*L) :
    (m:ℝ) ≤ V ∧ m*(M+c) ≤ (P+ε/2)*V := by
  have hv : (m:ℝ)*L ≤ P*V := le_trans (mul_le_mul_of_nonneg_left ht (by positivity)) hs
  have hn := mul_le_mul_of_nonneg_right hv (half_pos he).le
  have hc := mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α:=ℝ) m)
  constructor
  · apply le_of_mul_le_mul_right _ (hP.trans_le hL)
    linarith [mul_le_mul_of_nonneg_right hL hV]
  have hh : (m:ℝ)*c ≤ ε/2*V := by
    apply le_of_mul_le_mul_right _ hP
    linarith
  linarith

theorem catalogue_rate (hk : 1 ≤ k) (hw : k ≤ w) (he : 0 < ε) (hP : 0 < P) :
    ∀ᶠ L : ℝ in atTop, ∀ n b m : ℕ, 2*k ≤ n → ((min b (n^k):ℕ):ℝ) ≤ (n:ℝ)*exp L →
      (m:ℝ)*alphabetPrice n k w L ≤ P*n.choose k →
      ((Budget.catalogue n b w m).card:ℝ) ≤ exp ((P+ε)*n.choose k) := by
  let K := (2:ℝ)^k * k.factorial
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨δ,hd,hd'⟩ := exists_between (show (0:ℝ) < min 1 (ε/2/K) by positivity)
  rw [lt_min_iff,lt_div_iff₀ hK] at hd'
  let c := fee w δ + w*log 2
  filter_upwards [eventually_ge_atTop P,eventually_ge_atTop (c*P/(ε/2))]
    with L hL hc
  intro n b m hn hb hm
  have hn' : 1 ≤ n := by omega
  have hn'' : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have hv : 0 < L := hP.trans_le hL
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast hk.trans hw
  have ht : L ≤ alphabetPrice n k w L := by
    unfold alphabetPrice
    exact (le_mul_of_one_le_left hv.le hw').trans
      (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (log_nonneg hn'')))
  rw [div_le_iff₀ (half_pos he)] at hc
  obtain ⟨h₁,h₂⟩ := scale_words (Nat.cast_nonneg _) hP he hL ht hm (hc.trans_eq (mul_comm _ _))
  have hmn := (Nat.cast_le.mp h₁).trans (Nat.choose_le_pow _ _)
  apply le_trans (Budget.count hn' hk hw hmn hd hd'.1.le b)
  rw [exp_le_exp]
  have h₀ : δ*(n:ℝ)^k ≤ ε/2*n.choose k := by
    apply (mul_le_mul_of_nonneg_left (volume_price hn) hd.le).trans
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right hd'.2.le (by positivity)
  unfold c alphabetPrice at h₂
  unfold Budget.charge
  have hh := mul_le_mul_of_nonneg_left (extra_le hn' hv.le hb)
    (show 0 ≤ (m:ℝ)*w by positivity)
  linarith

end
end Typical.Boxes
