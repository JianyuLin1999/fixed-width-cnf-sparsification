import CapacityFill

/-!
# Exchanging load along two entries of a column
-/
namespace Flagship.Containers.Routing.Capacity
open Finset
open scoped Classical
noncomputable section
variable {I J : Type*} {L : Finset I} {R : Finset J}
variable {a : I → ℝ} {b : J → ℝ} {c f g : I → J → ℝ}
variable {i k : I} {j : J} {x y : ℝ}

def Loose (L : Finset I) (R : Finset J) (a : I → ℝ) (b : J → ℝ)
    (c : I → J → ℝ) (i : I) :=
  ∃ f, Best L R a b c f ∧ ∑ j ∈ R, f i j < a i

theorem exchange (hf : Best L R a b c f) (hi : i ∈ L) (hk : k ∈ L) (hj : j ∈ R)
    (hr : ∑ l ∈ R, f i l < a i) (hc : f i j < c i j) (hp : 0 < f k j) :
    Loose L R a b c k := by
  by_cases h : k = i
  · subst k
    exact ⟨f,hf,hr⟩
  let x := min (c i j - f i j) (min (a i - ∑ l ∈ R, f i l) (f k j))
  have hx : 0 < x := lt_min (sub_pos.mpr hc) (lt_min (sub_pos.mpr hr) hp)
  have hu : f i j + x ≤ c i j := by
    linarith [show x ≤ c i j - f i j from min_le_left _ _]
  let g := adjust f i j x
  have hg := box hf.1.1 (add_nonneg (hf.1.1.1 i j) hx.le) hu
  have hl : 0 ≤ g k j + -x := by
    simp only [g,adjust,h,false_and,if_false,add_zero]
    linarith [show x ≤ f k j from (min_le_right _ _).trans (min_le_right _ _)]
  have hf' : Feasible L R a b c (adjust g k j (-x)) := by
    refine ⟨box hg hl (by linarith [show g k j ≤ c k j from hg.2 k j]),?_,?_⟩
    · intro v hv
      unfold g
      rw [row hj,row hj]
      have h₁ : (if v=k then -x else 0) ≤ 0 := by split <;> linarith
      apply le_trans (add_le_of_nonpos_right h₁)
      split
      · next hvi =>
        subst v
        linarith [show x ≤ a i - ∑ l ∈ R, f i l from
          (min_le_right _ _).trans (min_le_left _ _)]
      · rw [add_zero]
        exact hf.1.2.1 v hv
    · intro l hl'
      unfold g
      rw [column hk,column hi]
      by_cases hlj : l=j <;> simp [hlj,hf.1.2.2 l hl',hf.1.2.2 j hj]
  refine ⟨_,⟨hf',?_⟩,?_⟩
  · intro e he
    unfold g
    rw [gain hk hj,gain hi hj,add_neg_cancel_right]
    exact hf.2 _ he
  · unfold g
    rw [row hj,row hj,if_neg h,if_pos rfl]
    linarith [hf.1.2.1 k hk]

theorem close (hf : Best L R a b c f) (hi : i ∈ L) (hj : j ∈ R)
    (hr : Loose L R a b c i) (hc : f i j < c i j) :
    ∑ k ∈ L, f k j = b j ∧ ∀ k ∈ L, 0 < f k j → Loose L R a b c k := by
  obtain ⟨g,hg,hs⟩ := hr
  let m (i : I) (j : J) := (f i j + g i j)/2
  have hm := blend hf hg
  have h₁ : ∑ l ∈ R, m i l < a i := by
    unfold m
    rw [←sum_div,sum_add_distrib]
    linarith [hf.1.2.1 i hi]
  have h₂ : m i j < c i j := by
    unfold m
    linarith [hg.1.1.2 i j]
  constructor
  · have he : ∑ k ∈ L, m k j = b j := fill hm hi hj h₁ h₂
    unfold m at he
    rw [←sum_div,sum_add_distrib] at he
    linarith [hf.1.2.2 j hj,hg.1.2.2 j hj]
  · intro k hk hp
    refine exchange hm hi hk hj h₁ h₂ ?_
    linarith [show 0 ≤ g k j from hg.1.1.1 k j]

end
end Flagship.Containers.Routing.Capacity
