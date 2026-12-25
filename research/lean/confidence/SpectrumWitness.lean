import SpectrumSplit

/-!
# A certificate for meeting each set in a list
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

def Meets (A : Graph V) (X : Finset V) : Prop := ∀ B ∈ A, ¬ Disjoint B X

omit [DecidableEq V] in
theorem Meets.mono (h : Meets A X) (hs : X ⊆ Y) : Meets A Y :=
  fun B hb hd => h B hb (hd.mono_right hs)

theorem witness (h : Meets A U) : ∃ S ⊆ U, S.card ≤ A.card ∧ Meets A S := by
  induction A using Finset.induction_on with
  | empty => exact ⟨∅,empty_subset _,le_rfl,by simp [Meets]⟩
  | @insert B A hb ih =>
    obtain ⟨S,hs,hc,hm⟩ := ih (fun D hd => h D (mem_insert_of_mem hd))
    obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp (h B (mem_insert_self _ _))
    refine ⟨insert v S,insert_subset hv' hs,?_,?_⟩
    · rw [card_insert_of_notMem hb]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right hc 1)
    intro D hd
    rcases mem_insert.mp hd with rfl|hd
    · exact not_disjoint_iff.mpr ⟨v,hv,mem_insert_self _ _⟩
    exact hm.mono (subset_insert _ _) D hd

theorem see (hw : ∀ v, 0 < w v) (ht : 0 ≤ t) {f : Finset V → ℝ}
    (hs : S ⊆ W) (hf : ∀ X, 0 ≤ f X) (ha : ∀ X, S ⊆ X → 1 ≤ f X) :
    1 ≤ 2^S.card * mean W (early w t) 1 f := by
  induction S using Finset.induction_on generalizing W f with
  | empty =>
    rw [card_empty,pow_zero,one_mul]
    refine (fixed W (early w t) 1 1).symm.le.trans ?_
    exact Profile.monotone zero_le_one (fun v _ => (early_mass hw ht v).1)
      (fun X _ => ha X (empty_subset _))
  | @insert v S hv ih =>
    obtain ⟨hv',hs'⟩ := insert_subset_iff.mp hs
    have hu : S ⊆ W.erase v :=
      fun i hi => mem_erase.mpr ⟨by rintro rfl; exact hv hi,hs' hi⟩
    have hi := ih (f:=fun X => f (insert v X)) hu (fun X => hf _) (fun X hx =>
      ha _ (insert_subset (mem_insert_self _ _) (hx.trans (subset_insert _ _))))
    have hn : 0 ≤ mean (W.erase v) (early w t) 1 f := by
      rw [←fixed (W.erase v) (early w t) 1 0]
      exact Profile.monotone zero_le_one (fun u _ => (early_mass hw ht u).1) (fun _ _ => hf _)
    rw [card_insert_of_notMem hv,pow_succ]
    conv_rhs => rhs; rw [←insert_erase hv',insert_mean (notMem_erase v W)]
    have he := mul_le_mul_of_nonneg_right (early_mass hw ht v).2
      (zero_le_one.trans hi)
    have h₀ := mul_nonneg (show 0 ≤ (2:ℝ)^S.card * 2 * exp (-(1 * early w t v)) by positivity) hn
    linarith

end
end Flagship.Containers.Routing.Precision.Spectrum
