import VaryMonotone
import VarySquare
import VarySlices

/-!
# A uniform lower bound for forcing every legal set
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

theorem force_algebra (ha : 0 < a) (hb : 0 < b)
    (hr : 1-x ≤ ((a-y*b)/a)^2) (hy : 0 < y) (hy' : y*b ≤ a) :
    (y*b)/a ≤ x := by
  have hn := div_nonneg (sub_nonneg.mpr hy') ha.le
  have hm : (a-y*b)/a ≤ 1 := (div_le_one ha).mpr (by nlinarith)
  have h := hr.trans (pow_le_of_le_one hn hm (by norm_num))
  rw [sub_div,div_self ha.ne'] at h
  linarith

variable [DecidableEq V]

theorem Chosen.section_bound (ht : Chosen W P p K f) (hs : S ∈ K) :
    avg W p (fun X => f (S ∪ X)) ≤
      (mass W (P/16) (afterSet K S) / mass W (P/16) K)^2 := by
  refine le_trans ?_ (ht.square (filter_subset _ K) (ht.ideal.after hs))
  apply avg_le ht.prob.pos.le ht.prob.small.le
  intro X hx
  by_cases h : S ∪ X ∈ K
  · simpa [mark,(after_mem ht.ideal).mpr h] using ht.union_le (ht.ideal.ground hs) hx
  have hh := le_of_not_gt (fun h' => h (ht.inside _ (union_subset (ht.ideal.ground hs) hx) h'))
  simpa only [mark,after_mem ht.ideal,h,if_false,mul_zero] using hh

theorem Chosen.section_lower (ht : Chosen W P p K f) (hs : S ∈ K) (hn : S.Nonempty) :
    ((1:ℝ)/16)^S.card * (mass W (P/16) (afterSet K S)/mass W (P/16) K) ≤
      avg W p (fun X => f (S ∪ X)) := by
  have hw := ht.ideal.ground hs
  have hg := ht.ideal.without_top hn
  have hu := ht.square (G:=without K S) (filter_subset _ K) hg
  have h₀ : 0 < P/16 := by linarith [ht.times.pos]
  have h₁ : P/16 < 1 := by linarith [ht.times.small]
  have hm := mass_pos ht.ideal h₀ h₁
  have hr := mass_pos (ht.ideal.after hs) h₀ h₁
  have hq := mass_pos hg h₀ h₁
  rw [ex_without ht.prob ht.inside hw,mass_without ht.ideal hw h₁] at hu
  rw [mass_without ht.ideal hw h₁] at hq
  have hl := force_algebra hm hr hu (pow_pos h₀ _) (sub_nonneg.mp hq.le)
  apply le_of_mul_le_mul_left _ (pow_pos ht.prob.pos S.card)
  rw [←mul_assoc,←mul_pow]
  refine le_trans ?_ hl
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by have := ht.prob.pos; positivity) (by linarith [ht.times.hi]) _) (div_pos hr hm).le

theorem Chosen.insert_lower (ht : Chosen W P p K f) (hs : S ∈ K) :
    (((1:ℝ)/16)^S.card)^2 ≤ avg W p (fun X => f (S ∪ X)) := by
  by_cases hn : S = ∅
  · simp [hn,ht.prob.one]
  have h := ht.section_lower hs (nonempty_iff_ne_empty.mpr hn)
  have hu := h.trans (ht.section_bound hs)
  have hp := ht.times.pos
  have hl := ht.times.small
  have hr := div_pos (mass_pos (ht.ideal.after hs) (show 0<P/16 by linarith)
    (show P/16<1 by linarith)) (mass_pos ht.ideal (p:=P/16) (by linarith) (by linarith))
  rw [sq] at hu
  rw [sq]
  exact (mul_le_mul_of_nonneg_left (le_of_mul_le_mul_right hu hr) (by positivity)).trans h

end
end Flagship.Containers.Routing.Erasure
