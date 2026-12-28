import QuadSixteen

/-!
# An eight-point intersection forces all remaining labels
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S L : Finset I}

open QuadDozen

theorem Failure.pair_cyclic (a : Failure W w f T J 5)
    (hp : RowAt f J P) (hr : RowAt f J R) (hs : RowAt f J S)
    (h₁ : ¬ P ⊆ R) (h₂ : ¬ R ⊆ S) (h₃ : ¬ S ⊆ P) :
    ((P ∩ R) ∩ S).card ≤ 4 := by
  obtain ⟨i,hi,hi'⟩ := not_subset.mp h₁
  obtain ⟨j,hj,hj'⟩ := not_subset.mp h₂
  obtain ⟨k,hk,hk'⟩ := not_subset.mp h₃
  have h := a.fam.cyclic_gain hp hr hs hi hi' hj hj' hk hk'
    (show (P ∩ R) ∩ S ⊆ P from inter_subset_left.trans inter_subset_left)
    (inter_subset_left.trans inter_subset_right) inter_subset_right
  have hz : left W w f T J < 6 := by have h := a.cap;norm_num at h;exact h
  have ht := extra_add (W:=W) (w:=w) (f:=f)
    (show (P ∩ R) ∩ S ⊆ J from inter_subset_right.trans hs.sub.1)
  apply a.fam.four_below_three
  unfold left at hz ⊢
  linarith only [h,hz,ht]

theorem Failure.eight_saturates (a : Failure W w f T J 5) (hn : J.card = 33)
    (hq : RowAt f J Q) (hx : extra W w f J Q < 3/2) (hp : RowAt f J P)
    (hd : Disjoint Q P) (hb : 13 ≤ P.card) (hu : RowAt f J R)
    (he : (P ∩ R).card = 8) (hk : (R \ P).Nonempty) :
    J \ (P ∪ Q) ⊆ R := by
  have h₁ : ¬ P ⊆ R := by
    intro hh
    rw [inter_eq_left.mpr hh] at he
    omega
  have h₂ : 8 < R.card := by
    rw [←he]
    refine card_lt_card ⟨inter_subset_right,?_⟩
    obtain ⟨k,hk⟩ := hk
    exact fun h => (mem_sdiff.mp hk).2 (mem_inter.mp (h (mem_sdiff.mp hk).1)).1
  intro i hi
  obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
  by_contra h
  have hh := a.fam.trace_bound hq (inter_subset_left.trans hp.sub.1 : P ∩ R ⊆ J)
    (hd.mono_right inter_subset_left) hi (fun h => hi' (mem_union_right _ h)) (b:=4) (by
      intro S hs _ hiS
      have h₃ : ¬ R ⊆ S := by
        intro hsub
        have ht := eighthalf a hn hu hs (fun e => h (e.symm ▸ hiS))
        rw [inter_eq_left.mpr hsub] at ht
        omega
      exact_mod_cast a.pair_cyclic hp hu hs h₁ h₃
        (fun hsub => hi' (mem_union_left _ (hsub hiS))))
  rw [he] at hh
  push_cast at hh
  linarith only [hh,hx]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
