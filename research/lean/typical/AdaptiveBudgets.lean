import EntropyMatch

/-!
# All budgets simultaneously, beyond the nominal saturation cap
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
open Real Color Flagship.Projected Flagship.Grouping
variable [Fintype J] [DecidableEq J] [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]


def clamp (n k b : ℕ) := min b (k*n^k)

theorem Depth_clamp (hk : 1 ≤ k) (n b : ℕ) : depth n k (clamp n k b) = depth n k b := by
  have hu : n^k ≤ k*n^k := Nat.le_mul_of_pos_left _ hk
  rw [depth,depth,clamp,min_assoc,min_eq_right hu]

theorem Interval.unclamp {x : Edge n k → Bool} (h : Interval (clamp n k b) L p ε x)
    (hk : 1 ≤ k) (hp : entropy p ≤ L) (he : 0 < ε) (hl : 0 < L) :
    Interval b L p ε x := by
  obtain ⟨m,hm,hf⟩ := h.1
  refine ⟨⟨m,hm,hf.more (min_le_left _ _) le_rfl⟩,?_⟩
  rintro ⟨Y,F,hw,ha,hs,hc⟩
  have hsize : F.card ≤ n^k := by
    rw [same_price] at hc
    have hv : (F.card:ℝ) ≤ n.choose k := by
      apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ)*L by positivity)
      have h' := le_mul_of_one_le_left hl.le (by exact_mod_cast hk : (1:ℝ) ≤ k)
      exact hc.trans (by rw [mul_comm (n.choose k:ℝ)];exact
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    exact (Nat.cast_le.mp hv).trans (Nat.choose_le_pow _ _)
  exact h.2 ⟨Y,F,hw,le_min ha ((active_le hw).trans (Nat.mul_le_mul_left k hsize)),hs,hc⟩

def Simultaneous (L p ε : ℝ) (x : Edge n k → Bool) :=
  ∀ b, L ≤ depth n k b → Interval b (depth n k b) p ε x

def powerLoss (n k : ℕ) (δ : ℝ) := (n.choose k:ℝ)/((n:ℝ)^δ)

theorem simultaneous (hk : 2 ≤ k) (hp : 0 < p) (ho : p < 1) (he : 0 < ε) (hd : 0 < δ) :
    ∃ L : ℝ, 0 < L ∧ ∀ n : ℕ, 2*k ≤ n →
    ((bitLaw p hp ho).iid _).Pr
      (fun x : Edge n k → Bool => ¬Simultaneous L p ε x) ≤
        (k*(n:ℝ)^k + 1) * (3*exp (-powerLoss n k δ)) := by
  obtain ⟨L,hL,hp',h⟩ := entropy_match hk hp ho he (by positivity : 0 < δ/(k:ℝ))
  refine ⟨L,hL,?_⟩
  intro n hn
  let μ := (bitLaw p hp ho).iid (Edge n k)
  let P := fun b (x : Edge n k → Bool) =>
    L ≤ depth n k b ∧ ¬Interval b (depth n k b) p ε x
  have hn' : 1 ≤ n := by omega
  have hx : ∀ b, μ.Pr (P b) ≤ 3*exp (-powerLoss n k δ) := by
    intro b
    by_cases hb : L ≤ depth n k b
    · have h₀ := h n b hn hb
      refine (μ.pr_le (P:=P b) (fun x hx => hx.2)).trans (h₀.trans ?_)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [exp_le_exp,neg_le_neg_iff,powerLoss]
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (exp_pos _)
      have hu := (depth_eq (k:=k) (by omega) hn' (hL.trans_le hb)).2
      have hv := hu.trans (pow_le_pow_right₀ (by exact_mod_cast hn') (by omega : k-1 ≤ k))
      have ht := log_le_log (exp_pos _) hv
      rw [log_exp,log_pow] at ht
      rw [rpow_def_of_pos (by positivity),exp_le_exp]
      apply (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ δ/(k:ℝ))).trans
      exact le_of_eq (by field_simp)
    have hh : μ.Pr (P b) = 0 := by simp [Law.Pr,P,hb]
    rw [hh];positivity
  let S := range (k*n^k+1)
  refine le_trans ?_ ((μ.pr_all S P).trans ((sum_le_sum (fun i _ => hx i)).trans ?_))
  · apply μ.pr_le
    intro x hx
    unfold Simultaneous at hx
    obtain ⟨b,ha,hb⟩ := not_forall.mp hx |>.imp (fun b h => Classical.not_imp.mp h)
    refine ⟨clamp n k b,mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _)),?_⟩
    unfold P
    rw [Depth_clamp (by omega : 1 ≤ k)]
    exact ⟨ha,fun h => hb (h.unclamp (by omega) (hp'.trans ha) he (hL.trans_le ha))⟩
  simp [S]

end
end Typical.Boxes
