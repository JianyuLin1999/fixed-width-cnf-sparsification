import MixCoordinate
import MixForce

/-!
# Fractional domination of the probability of a decreasing event
-/
namespace Flagship.Containers.Routing.Rounding.Mixture
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W U X Y S F E : Finset V} {v₀ : V}
variable {a : I → ℝ} {p q : V → ℝ} {b c t s x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable {D : Finset V → Prop} {A : I → Finset V → Prop} {B : Finset I} {v : V}

theorem prob_shift (W : Finset V) (p : V → ℝ) (A : I → Finset V → Prop) (v : V)
    (B : Finset I) (i : I) : prob W p (shift A v B i) =
    if i ∈ B then prob W p (A i) else prob W p (fun X => A i (insert v X)) := by
  unfold shift
  by_cases hi : i ∈ B <;> simp [hi]

theorem witness_bound (hp : ∀ v, 0 ≤ p v ∧ p v < 1)
    (ha : ∀ i ∈ J, 0 ≤ a i) (hd : ∀ i ∈ J, down (A i))
    (he : ∀ i ∈ J, A i ∅) (hc : paid W J a A D) :
    value J a (fun i => prob W p (A i)) ≤ prob W p D := by
  have hv : Valid p := fun v => ⟨(hp v).1,(hp v).2.le⟩
  induction W using Finset.induction_on generalizing A D with
  | empty =>
    have hm : D ∅ := by
      by_contra! hn
      obtain ⟨E,h,hs,_⟩ := hc ∅ (empty_subset _) hn
      exact hs.ne_empty (subset_empty.mp h)
    have hz : (∑ i ∈ J, a i * log (prob ∅ p (A i))) = 0 :=
      sum_eq_zero fun i hi => by simp [prob,mean,weight,he i hi]
    rw [value,hz,exp_zero]
    simp [prob,mean,weight,hm]
  | @insert v W hw ih =>
    simp_rw [prob_step hw]
    rcases (hp v).1.eq_or_lt with heq|hpos
    · simpa only [← heq,sub_zero,one_mul,zero_mul,add_zero] using ih hd he hc.restrict
    refine coordinate hpos (hp v).2 ha (fun i hi => prob_pos hp (he i hi) W)
      (fun i hi => ⟨prob_nonneg hv _ _,down.partial (D:=A i) (hd i hi) hv v⟩)
      (ih hd he hc.restrict) (prob_nonneg hv _ _) ?_
    intro B hb hl hh
    have h₁ : ∀ i ∈ J, shift A v B i ∅ := by
      intro i hi
      unfold shift
      split
      · exact he i hi
      apply down.start (D:=fun X => A i (insert v X)) _ (hh i hi (by assumption))
      exact fun h => hd i hi (insert_subset_insert v h)
    have hu := ih (down_shift hd v B) h₁ (hc.force ha hd hb hl h₁)
    simpa only [prob_shift] using hu

end
end Flagship.Containers.Routing.Rounding.Mixture
