import PivotalPerturb

/-!
# Choosing a finite ground set for a prescribed excess
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Pivotal
open Shadow
variable {X Z D : Finset V} {c w : ℝ} {f : Finset V → ℝ}

omit [DecidableEq V] in
theorem empty_bound (hb : Based H W) (hp : 0 ≤ p) : loss (odds p) H W ≤ p*W.card := by
  have hz : 0 ≤ odds p := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hp)
  have he : Legal H ∅ := fun E he hs => (hb E he).1.ne_empty (subset_empty.mp hs)
  have hh : 1 ≤ downMass (odds p) (Legal H) W := by
    refine le_trans ?_ (single_le_sum (f:=downWeight (odds p) (Legal H))
      (fun Z _ => ?_) (by simp : ∅ ∈ W.powerset))
    · simp [downWeight,he]
    unfold downWeight; split <;> positivity
  rw [loss,odds_one,Real.log_exp]
  exact sub_le_self _ (Real.log_nonneg hh)

theorem ground (hd : 0 < d) (h : (k:ℝ)+1 < y) :
    ∃ n : ℕ, k < n ∧ (k:ℝ)+1 ≤ d*(n-k:ℝ) ∧
      (k+1:ℝ)*n < (n-k:ℝ)*y := by
  have ht := sub_pos.mpr h
  obtain ⟨n,hn⟩ := exists_nat_gt
    (max ((k:ℝ) + (k+1)/d) (k*y / (y-(k+1))))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hn
  have h₃ := (div_lt_iff₀ hd).mp
    (show ((k:ℝ)+1)/d < n-k by linarith)
  have h₄ := (div_lt_iff₀ ht).mp h₂
  have hr : (k:ℝ) < n := by linarith [show 0 < ((k:ℝ)+1)/d by positivity]
  exact ⟨n,by exact_mod_cast hr,by linarith,by linarith⟩

theorem excessive (hk : k < W.card) (hp : 0 < p) (hw : 0 ≤ w)
    (hd : 0 < d) (hh : (k:ℝ)+1 ≤ d*(W.card-k:ℝ)) (hx : 0 ≤ x)
    (h₁ : p*x ≤ q-d) (h₂ : (w+d)*x ≤ q-d) (hb : 0 < b)
    (hc : (k+1:ℝ)*W.card < (W.card-k:ℝ)*(b*((1+x)^(k+1)-1))) :
    loss (odds p) (powersetCard (k+1) W) W <
      b*avg (powersetCard (k+1) W) W q w := by
  have hr := full_rank W (Nat.succ_pos k)
  have hf := empty_bound (fun E he => ⟨(hr E he).1,(hr E he).2.1⟩) hp.le
  apply lt_of_le_of_lt hf
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (k:ℝ)+1)
  exact lt_of_lt_of_le (show ((k:ℝ)+1)*(p*W.card) <
    b*((W.card-k:ℝ)*p*((1+x)^(k+1)-1)) by
      linarith [mul_lt_mul_of_pos_left hc hp])
    ((mul_le_mul_of_nonneg_left (full_lower hk hw hd hh hp.le hx h₁ h₂) hb.le).trans_eq
      (by ring))

end Pivotal

end
end Flagship.Containers.Routing
