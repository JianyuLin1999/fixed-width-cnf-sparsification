import RootCounter

/-!
# The exact unrestricted price multiplier on nested families
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Shadow
variable {X Z : Finset V} {L : Finset V → Finset V → Prop}
variable {u z : Finset V × Finset V}

variable {c : ℝ}

theorem nested_fixed (h : Nested H) (hh : Based H W)
    (hq : 0 < q) (ha : 0 ≤ a)
    (hc : chance (b*q) ≤ chance a*chance b) : Pays H W q a b := by
  have he : b*q ≤ jointLoss a b := by rwa [←chance_order,joint_exact ha]
  have hm (n : ℕ) : b ≤ sequence a q n := by
    induction n with
    | zero =>
      rw [sequence,le_div_iff₀ hq]
      exact he.trans (joint_le ha _)
    | succ n ih =>
      rw [sequence,le_div_iff₀ hq]
      apply he.trans
      rw [←chance_order,joint_exact ha,joint_exact ha]
      exact mul_le_mul_of_nonneg_left (chance_increasing ih) (chance_nn ha)
  have hr : ranked H W (W.card+1) := fun E he =>
    ⟨(hh E he).1,(hh E he).2,(card_le_card (hh E he).2).trans (Nat.le_succ _)⟩
  obtain ⟨G,hg,hd⟩ := nested_rate h hr ha hq
  exact ⟨G,hg,(mul_le_mul_of_nonneg_right (hm _) (bill_pos hq.le G)).trans hd⟩

theorem quarter_point : chance (Real.log (4/3)) = 1/4 := by
  rw [chance,Real.exp_neg,Real.exp_log (by norm_num)]
  norm_num

theorem nested_quarter (h : Nested H) (hh : Based H W)
    (hq : 0 < q) (hp : 4*Real.log (4/3)*q ≤ p) (hu : p ≤ 1) (hy : Heavy q y H) :
    coin W p (okay H) ≤ Real.exp (-(p*y/(4*q))) := by
  have hp₀ : 0 < p := lt_of_lt_of_le
    (mul_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) hq) hp
  have ht : Real.log (4/3) ≤ p/(4*q) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hm := chance_increasing ht
  rw [quarter_point] at hm
  have hh' : p/(4*q)*q ≤ p * chance (p/(4*q)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hm hp₀.le)
    field_simp
    linarith
  rw [show p*y/(4*q) = p/(4*q)*y by ring]
  exact nested_tail h hh hq hp₀.le hu (by positivity) hh' hy

theorem nested_quarter_sharp (hc : 0 < c) (hc' : c < 4*Real.log (4/3)) (he : 0 < e) :
    ∃ q : ℝ, 0 < q ∧ q < e ∧ c*q < 1 ∧
    ∃ (T : Type) (_ : DecidableEq T) (A : Graph T) (U : Finset T),
      Nested A ∧ Based A U ∧ Heavy q 1 A ∧ (∃ G, Covers G A ∧ bill q G = 1) ∧
      Real.exp (-(c/4)) < coin U (c*q) (okay A) := by
  apply nested_obstruction hc _ (by positivity) he
  have h : chance (c/4) < chance (Real.log (4/3)) := by
    rw [←not_le,chance_order]
    linarith
  rw [quarter_point] at h
  nlinarith

end Shadow

end
end Flagship.Containers.Routing
