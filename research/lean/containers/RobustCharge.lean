import RobustSwitch

/-!
# A summable estimate independent of the number of vertices
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


variable {h s m j : ℕ} {X D Z : Finset V} {u : ℝ}

theorem free_switch (hr : ∀ E ∈ H, E.card ≤ r) (hw : ∀ E ∈ H, E ⊆ W)
    (hs : r+1 = 2*s) (hq : 0 ≤ q) (ht : 1024*q ≤ t) :
    (∑ X ∈ W.powerset with Legal H X, t^X.card * bill q (big H r X)) ≤
      ∑ Y ∈ W.powerset, t^Y.card * (1/2:ℝ)^(8*s) := by
  have ht' : 0 ≤ t := le_trans (by positivity) ht
  simp_rw [bill_sum,mul_sum]
  refine (push (B := W.powerset) (M := fun Y => (found H Y).powerset)
    (g := fun Y _ => t^Y.card * (1/2:ℝ)^(10*s)) ?_ ?_ ?_).trans ?_
  · intro X hx F hf
    obtain ⟨hX,hl⟩ := mem_filter.mp hx
    obtain ⟨⟨D,hd,rfl⟩,_⟩ := lives (big_live hf)
    exact ⟨apart (big_live hf),mem_powerset.mpr
      (union_subset (mem_powerset.mp hX) (sdiff_subset.trans (hw D hd))),
      mem_powerset.mpr (finds hl (big_live hf))⟩
  · intro Y _ _ _
    positivity
  · intro X _ F hf
    have hh := (mem_filter.mp hf).2
    exact atom_move hq ht (apart (big_live hf)) (by omega)
  · refine sum_le_sum fun Y _ => ?_
    rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
    have h₀ : (2:ℝ)^(found H Y).card ≤ 2^(2*s) :=
      pow_le_pow_right₀ (by norm_num) ((found_size hr _).trans (by omega))
    refine (mul_le_mul_of_nonneg_right h₀ (by positivity :
      0 ≤ t^Y.card * (1/2:ℝ)^(10*s))).trans_eq ?_
    rw [show 10*s = 2*s + 8*s by omega,pow_add,one_div,inv_pow,inv_pow]
    field_simp

theorem expected_bill (hr : ∀ E ∈ H, E.card ≤ r) (hw : ∀ E ∈ H, E ⊆ W)
    (hs : r+1 = 2*s) (hq : 0 ≤ q) (ha : 1024*q ≤ a) :
    law W a (fun X => if Legal H X then bill q (big H r X) else 0) ≤ (1/2:ℝ)^(8*s) := by
  have ht : 1024*q ≤ odds a := by unfold odds; linarith [Real.add_one_le_exp a]
  have hu := free_switch hr hw hs hq ht
  unfold law op
  simp only [mul_ite,mul_zero,← sum_filter]
  have ht' : 0 < (Real.exp a)^W.card := by positivity
  rw [div_le_iff₀ ht',mul_comm]
  simpa only [←sum_mul,cube_eval,odds_one] using hu

def fail (H : Graph V) (r : ℕ) (q x : ℝ) (X : Finset V) : Prop :=
  Legal H X ∧ x < bill q (big H r X)

theorem retry (hr : ∀ E ∈ H, E.card ≤ r) (hw : ∀ E ∈ H, E ⊆ W)
    (hs : r+1 = 2*s) (hq : 0 ≤ q) (ha : 1024*q ≤ a) (hx : 0 < x) :
    law W a (fun X => if fail H r q x X then 1 else 0) ≤ (1/2:ℝ)^(8*s)/x := by
  have ha' : 0 ≤ a := le_trans (by positivity) ha
  rw [le_div_iff₀ hx]
  refine le_trans ?_ (expected_bill hr hw hs hq ha)
  unfold law op
  rw [div_mul_eq_mul_div, sum_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun X _ => ?_
  have hn := odds_nonneg ha'
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  dsimp only
  by_cases h : fail H r q x X
  · rw [if_pos h,if_pos h.1,one_mul]
    exact h.2.le
  · rw [if_neg h,zero_mul]
    split
    · exact bill_pos hq _
    · exact le_rfl

end
end Flagship.Containers.Routing
