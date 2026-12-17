import RankSchedule

/-!
# Paying for all rank reductions at once
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


variable {h s m j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {P T J : Finset V}


theorem accumulated (hr : r ≤ 2^j) (hs : s < k) (hv : k-s = 1 ∨ k-s ≤ s)
    (hd : k-s = drops k j) (hd' : 0 ≤ d) (m : ℕ) :
    (factor r k s + total s * (1+2*d)^m) * (1+2*d) ≤ total k * (1+2*d)^(m+1) := by
  have h₀ := factor_small hr hs hv hd
  have h₁ : (1/2:ℝ)^k ≤ (1/2:ℝ)^(s+1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
  rw [pow_succ] at h₁
  have h₂ : factor r k s + total s ≤ total k := by unfold total;linarith
  have h₃ : (1:ℝ) ≤ (1+2*d)^m := one_le_pow₀ (by linarith)
  rw [pow_succ,←mul_assoc (total _)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₂ (by positivity :
    0 ≤ (1+2*d)^m))
  rw [add_mul]
  exact add_le_add (le_mul_of_one_le_right (factor_nn _ _ _) h₃) le_rfl

theorem link_budget (hj : 2 ≤ j) (hR : r ≤ 2^j)
    (hq : 0 < q) (hu : d ≤ 1/2) (hd : 0 ≤ d)
    (hr : ranked H W r) (ha : A ⊆ H) (hA : ranked A W k)
    (ht : thinLinks H W q x d) (hx : 0 ≤ x) (hk : (k:ℝ) < rateStep j ^m) :
    ∃ G, Covers G A ∧ bill q G ≤ total k * (1+2*d)^m * envelope W (256*q) x d m := by
  induction m generalizing k H A x with
  | zero =>
    rw [pow_zero] at hk
    have hem : A = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun E he => ?_
      have h := (card_pos.mpr (hA E he).1).trans_le (hA E he).2.2
      have : (1:ℝ) ≤ k := by exact_mod_cast h
      linarith
    subst A
    refine ⟨∅,by simp [Covers],?_⟩
    rw [bill_none]
    exact mul_nonneg (mul_nonneg (total_nn _) (by positivity))
      (envelope_pos (by positivity) hd hx)
  | succ m ih =>
    by_cases hk' : k = 0
    · have hem : A = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun E he => ?_
        have h := (card_pos.mpr (hA E he).1).trans_le (hA E he).2.2
        omega
      subst A
      refine ⟨∅,by simp [Covers],?_⟩
      rw [bill_none]
      exact mul_nonneg (mul_nonneg (total_nn _) (by positivity))
        (envelope_pos (by positivity) hd hx)
    obtain ⟨s,hs,hv,hD,hle⟩ := drop_ok (Nat.pos_of_ne_zero hk') hj
    rw [pow_succ] at hk
    have hke := lt_of_mul_lt_mul_right (hle.trans_lt hk) (step_pos _).le
    obtain ⟨X,hX,hB⟩ := affordable hr ha hA hq ht hu hd hv
      (mul_nonneg (total_nn s) (by positivity : 0 ≤ (1+2*d)^m)) m
    obtain ⟨hh,he⟩ := advanced hr A X s
    obtain ⟨G,hg,hg'⟩ := ih (hr.shift X) hh he (ht.shift hX hd) (by positivity) hke
    refine ⟨_,lift_advance hX ha hg,?_⟩
    calc
      _ ≤ bill q (delayed H A X s) + bill q G := subadd (fun _ => hq.le) _ _
      _ ≤ _ := (add_le_add le_rfl hg').trans (hB.trans (by
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right (accumulated hR hs hv hD hd m)
          (envelope_pos (by positivity) hd hx)))

end
end Flagship.Containers.Routing
