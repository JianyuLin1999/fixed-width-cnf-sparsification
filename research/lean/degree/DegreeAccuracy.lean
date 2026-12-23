import DegreeTune

/-!
# A prefactor tending to the singleton limit for every maximum degree
-/
namespace Flagship.Containers.Routing.Degree
open Finset Function Fragments
open scoped Classical
noncomputable section
open Shadow
variable {V : Type*} [DecidableEq V] {H A B G : Graph V} {W X S E : Finset V} {v : V}
variable {f : Finset V → ℝ} {q a u b c x δ : ℝ} {m d r : ℕ}

/-- At fixed degree the factor in front of the normalized price tends to one. -/
theorem close (hb : Based H W) (hm : 0 < m) (hd : Bounded (trim H) (m^m))
    (hq : 0 < q) (hx : 0 < x) (hx' : x ≤ 1)
    (ha : 4*(m:ℝ)*q ≤ a*x^2) (hu : a ≤ 1) :
    Pays H W q a (a/((1+2*x+2*x^2)*q)) := by
  have hp : 0 < a := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) ha)
    (sq_nonneg _)
  refine extend hb hp.le (trim_subset _) (trim_cover _) ?_
  let A := (trim H).filter fun E => ¬m < E.card
  let B := (trim H).filter fun E => m < E.card
  have hs : A ∪ B = trim H := (union_comm _ _).trans (filter_union_filter_not_eq _ _)
  have hr : ranked A W m := by
    intro E he
    obtain ⟨h,h'⟩ := mem_filter.mp he
    obtain ⟨hn,hw⟩ := hb E (trim_subset _ h)
    exact ⟨hn,hw,le_of_not_gt h'⟩
  have hl : Thin B q a (1/x^2) :=
    tuned_long hm (hd.sub (filter_subset _ _)) (fun _ he => (mem_filter.mp he).2)
      hq hx hx' ha
  have ht : Based (A ∪ B) W := by rw [hs];exact fun E he => hb E (trim_subset _ he)
  have hc := blend hp hu hq (by positivity) (by positivity) ht
    (tuned_short hr hm hq hx hx' ha) hl
  rwa [hs,show (1+x)^2+x^2=1+2*x+2*x^2 by ring] at hc

theorem tuned (hb : Based H W) (hm : 0 < m) (hd : Bounded (trim H) (m^m))
    (hq : 0 < q) (hx : 0 < x) (hx' : x ≤ 1)
    (ha : 4*(m:ℝ)*q ≤ a*x^2) (hu : a ≤ 1) (hh : Heavy q b H) :
    coin W a (okay H) ≤ Real.exp (-(a*b/((1+2*x+2*x^2)*q))) := by
  have hp : 0 < a := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) ha)
    (sq_nonneg _)
  obtain ⟨G,hg,h⟩ := Pivotal.prob hb hp.le hu (close hb hm hd hq hx hx' ha hu)
  refine h.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left (hh _ hg) (by positivity)

end
end Flagship.Containers.Routing.Degree
