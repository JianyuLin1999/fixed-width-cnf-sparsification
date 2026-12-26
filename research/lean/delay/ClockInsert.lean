import ClockSlope
import ClockReverse

/-!
# The cost of inserting a legal set
-/
namespace Flagship.Containers.Routing.Vertex
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {P p a b c d α β γ : V → ℝ}
variable {q t s x y z w u₀ ρ ℓ δ η : ℝ} {j k r m n : ℕ}
open Erasure (IdealOn Inside)

open Erasure (afterSet after_mem without Decreases)

section
variable [DecidableEq V]

theorem mass_without (hk : IdealOn W K) (hs : S ⊆ W) (p : V → ℝ) :
    mass W p (without K S) = mass W p K - (∏ i ∈ S, p i) * mass W p (afterSet K S) := by
  have he : ∀ X, Erasure.mark (without K S) X = Erasure.mark K X - (if S ⊆ X then Erasure.mark K X else 0) := by
    intro X
    by_cases h : S ⊆ X <;> simp [h,Erasure.mark,without]
  have hh : (fun X => Erasure.mark K (S ∪ X)) = Erasure.mark (afterSet K S) := by
    funext X; simp [Erasure.mark,after_mem hk]
  unfold mass
  rw [show Erasure.mark (without K S) = _ from funext he,avg_minus,avg_pin hs,hh]

theorem ex_without (hf : Density W p f) (hi : Inside W K f)
    (hs : S ⊆ W) :
    ex W p f (Erasure.mark (without K S)) = 1-(∏ i ∈ S, p i)*avg W p (fun X => f (S ∪ X)) := by
  have hh : ∀ X ⊆ W, f X * Erasure.mark (without K S) X = f X - (if S ⊆ X then f X else 0) := by
    intro X hx
    rcases (hf.nn X hx).eq_or_lt with h|h
    · simp [←h]
    by_cases hs : S ⊆ X <;> simp [hs,Erasure.mark,without,hi _ hx h]
  unfold ex
  rw [avg_congr hh,avg_minus,avg_pin hs,hf.one]
end

section
variable [DecidableEq V]

theorem Chosen.section_bound (ht : Chosen W P p K f) (hs : S ∈ K) :
    avg W p (fun X => f (S ∪ X)) ≤
      (mass W (P/16) (afterSet K S) / mass W (P/16) K)^2 := by
  refine le_trans ?_ (ht.square (filter_subset _ K) (ht.ideal.after hs))
  apply avg_le ht.prob.pos.le ht.prob.small.le
  intro X hx
  by_cases h : S ∪ X ∈ K
  · simpa [Erasure.mark,(after_mem ht.ideal).mpr h] using ht.union_le (ht.ideal.ground hs) hx
  have hh := le_of_not_gt (fun h' => h (ht.inside _ (union_subset (ht.ideal.ground hs) hx) h'))
  simpa only [Erasure.mark,after_mem ht.ideal,h,if_false,mul_zero] using hh

theorem Chosen.section_lower (ht : Chosen W P p K f) (hs : S ∈ K) (hn : S.Nonempty) :
    ((1:ℝ)/16)^S.card * (mass W (P/16) (afterSet K S)/mass W (P/16) K) ≤
      avg W p (fun X => f (S ∪ X)) := by
  have hw := ht.ideal.ground hs
  have hg := ht.ideal.without_top hn
  have hu := ht.square (G:=without K S) (filter_subset _ K) hg
  have h₀ := ht.times.ref_pos
  have h₁ := ht.times.ref_lt
  have hm := mass_pos ht.ideal h₀ h₁
  have hr := mass_pos (ht.ideal.after hs) h₀ h₁
  have hq := mass_pos hg h₀ h₁
  rw [ex_without ht.prob ht.inside hw,mass_without ht.ideal hw (P/16)] at hu
  rw [mass_without ht.ideal hw (P/16)] at hq
  have hp : 0 < ∏ i ∈ S, p i := prod_pos fun i _ => ht.prob.pos i
  have ha : 0 < ∏ i ∈ S, (P/16) i := prod_pos fun i _ => h₀ i
  have hl := Erasure.force_algebra hm hr hu ha (sub_nonneg.mp hq.le)
  apply le_of_mul_le_mul_left _ hp
  rw [←mul_assoc]
  refine le_trans ?_ hl
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (div_pos hr hm).le
  rw [←prod_const (s:=S),←prod_mul_distrib]
  apply prod_le_prod
  · intro i _
    exact mul_nonneg (show 0 ≤ p i from ht.prob.pos.le i) (by norm_num)
  intro i _
  change p i * (1/16) ≤ P i / 16
  linarith [ht.times.hi i]

theorem Chosen.insert_lower (ht : Chosen W P p K f) (hs : S ∈ K) :
    (((1:ℝ)/16)^S.card)^2 ≤ avg W p (fun X => f (S ∪ X)) := by
  by_cases hn : S = ∅
  · simp [hn,ht.prob.one]
  have h := ht.section_lower hs (nonempty_iff_ne_empty.mpr hn)
  have hu := h.trans (ht.section_bound hs)
  have hr := div_pos (mass_pos (ht.ideal.after hs) ht.times.ref_pos ht.times.ref_lt)
    (mass_pos ht.ideal ht.times.ref_pos ht.times.ref_lt)
  rw [sq] at hu
  rw [sq]
  exact (mul_le_mul_of_nonneg_left (le_of_mul_le_mul_right hu hr) (by positivity)).trans h
end

section
theorem avg_shrink [DecidableEq V] (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hd : Decreases W h) (hx : X ⊆ W) (hi : i ∈ W) (hn : i ∉ X) :
    avg (insert i X) a h ≤ avg X a h := by
  have hh : avg X a (fun Y => h (insert i Y)) ≤ avg X a h :=
    avg_le ha ha' fun Y hy => hd.2 Y _ (subset_insert i Y)
      (insert_subset_iff.mpr ⟨hi,hy.trans hx⟩)
  rw [avg_insert hn]
  nlinarith [show 0 ≤ a i from ha i]

theorem decreasing_avg (hd : Decreases W h) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Decreases W (fun X => Vertex.avg X a h) := by
  classical
  refine ⟨fun X hx => avg_nn ha ha' (fun Y hy => hd.1 _ (hy.trans hx)),?_⟩
  intro X Y hxy hy
  have hX := hxy.trans hy
  have hh : ∀ S ⊆ W, Vertex.avg (S ∪ X) a h ≤ Vertex.avg X a h := by
    intro S hs
    induction S using Finset.induction_on with
    | empty => simp
    | @insert v S hv ih =>
      obtain ⟨hi,hS⟩ := insert_subset_iff.mp hs
      rw [insert_union]
      by_cases hm : v ∈ S ∪ X
      · rw [insert_eq_of_mem hm]; exact ih hS
      exact (avg_shrink ha ha' hd (union_subset hS hX) hi hm).trans (ih hS)
  simpa only [union_eq_left.mpr hxy] using hh Y hy

variable [DecidableEq V]

theorem Chosen.cancel (ht : Chosen W P p K f) (hs : S ⊆ W) (hx : X ⊆ W) :
    f X * (f (S ∪ X) / f X) = f (S ∪ X) := by
  rcases (ht.prob.nn _ hx).eq_or_lt with he|he
  · have hh := (ht.prob.nn _ (union_subset hs hx)).antisymm
      ((ht.union_le hs hx).trans he.ge)
    simp [←hh]
  exact mul_div_cancel₀ _ he.ne'

theorem Chosen.shift (ht : Chosen W P p K f) (hs : S ∈ K) (hh : Decreases W h) :
    ((1:ℝ)/16)^(4*S.card) * ex W p f h ≤ ex W p (fun X => f (S ∪ X))
      (fun X => avg X reduced h) := by
  let g := fun X => f (S ∪ X)/f X
  have hw := ht.ideal.ground hs
  have he : ex W p f g = avg W p (fun X => f (S ∪ X)) :=
    avg_congr (fun X hx => ht.cancel hw hx) p
  have hg : ∀ X ⊆ W, 0 < f X → 0 ≤ g X ∧ g X ≤ 1 :=
    fun X hx hp => ⟨div_nonneg (ht.prob.nn _ (union_subset hw hx)) hp.le,
      (div_le_one hp).mpr (ht.union_le hw hx)⟩
  have hb := ht.transfer hh hg
  rw [he] at hb
  have hl := pow_le_pow_left₀ (sq_nonneg _) (ht.insert_lower hs) 2
  rw [←pow_mul,←pow_mul,show S.card*(2*2)=4*S.card by omega] at hl
  refine (mul_le_mul_of_nonneg_right hl
    (ht.prob.lower (h:=h) (fun _ hx _ => hh.1 _ hx))).trans (hb.trans_eq ?_)
  refine avg_congr (fun X hx => ?_) p
  dsimp only [g]
  rw [←mul_assoc,ht.cancel hw hx]
end

end
end Flagship.Containers.Routing.Vertex
