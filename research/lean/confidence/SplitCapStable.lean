import SplitCapJump

/-!
# Stabilization of the distance to the first jump
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {A W U X Y S F E D B Z : Finset V} {v₀ u₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

theorem jump_minimum (m : ℕ) : firstExcess 137 ≤ firstExcess m := by
  obtain ⟨ht,hx,hu⟩ := jump_price m
  rcases eq_or_lt_of_le hu with he|hu
  · rw [he]
    exact (jump_price 137).2.2
  have hp : (0:ℝ) ≤ m + firstExcess m := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  obtain ⟨W,H,w,f,hw,hr,hc,hi,ho⟩ := one_system (realize (r:=2) (by decide) hp)
  have hl : left W w f (m+firstExcess m) univ ≤ m+firstExcess m :=
    sub_le_self _ (sum_nonneg fun v _ => (hw v).le)
  obtain ⟨n,_,R,_,a,hd⟩ := (of_optima hw hr hc hi ho).focus
    (hl.trans_lt (add_lt_add_right hu (m:ℝ))) (by simpa using ht)
  have he : 2^n+1 ≤ index 2 (left W w f (m+firstExcess m) R) := le_trans a.size
    (a.graph_sub hw hr hc ho)
  exact (jump_decreases a.cutoff).trans (((jump_at a.left_gt.le).mpr he).trans
    (hd.trans (by linarith only [hl])))

theorem jump_stable (hm : 137 ≤ m) : firstExcess m = firstExcess 137 :=
  le_antisymm (jump_decreases hm) (jump_minimum m)

theorem jump_interval (hm : (m:ℝ) ≤ T) :
    index 2 T = 2^m ↔ T-m < firstExcess m := by
  have hp : 2^m ≤ index 2 T := powers (by decide) hm
  rw [←not_le,jump_at hm]
  omega

theorem stable_interval (hn : 137 ≤ m) (hm : (m:ℝ) ≤ T) :
    index 2 T = 2^m ↔ T-m < firstExcess 137 := by
  rw [jump_interval hm,jump_stable hn]

theorem single_check_iff :
    (∀ T : ℝ, 0 ≤ T → index 2 T = 2 ^ ⌊T⌋₊) ↔
      threshold 2 (2^137+1) = 138 := by
  rw [←graph_checks_iff]
  constructor
  · intro h
    simpa only [show ((137:ℕ):ℝ)+1 = 138 by norm_num] using h 137 (by decide) le_rfl
  intro h m _ _
  have hs : firstExcess 137 = 1 := by
    rw [firstExcess,h]
    norm_num
  have he := le_antisymm (jump_price m).2.2 (hs ▸ jump_minimum m : 1 ≤ firstExcess m)
  rw [firstExcess] at he
  linarith only [he]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
