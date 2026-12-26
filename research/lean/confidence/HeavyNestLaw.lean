import HeavyNest

/-!
# The longest exposed light projection governs the conditional bound
-/
namespace Flagship.Containers.Routing.Precision.Heavy
open Finset Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
open scoped FinsetFamily
open Spectrum
variable {H G : Graph ℕ} {W S E Y A B C D : Finset ℕ} {w u : ℕ → ℝ}
variable {t T x : ℝ} {k r : ℕ}
variable {m d : ℕ}

theorem inside_edge (hs : E ⊆ W) (he : ∀ i ∈ W, u i = 1) (t : ℝ) :
    survive {E} W u t = miss t E.card := by
  have hd : Disjoint E (W \ E) := disjoint_sdiff_self_right
  have he' : ∀ i ∈ E, u i = 1 := fun i hi => he i (hs hi)
  rw [←edge E t,←law_change he',survive,survive]
  have h := Profile.blocks hd u t (okay {E})
  rw [union_sdiff_of_subset hs] at h
  rw [h]
  apply Profile.same _ u t
  intro X _
  refine Eq.trans ?_ (fixed (W \ E) u t (okay {E} X))
  apply Profile.same _ u t
  intro Y hy
  have hh : E ⊆ X ∪ Y ↔ E ⊆ X :=
    ⟨fun h i hi => (mem_union.mp (h hi)).resolve_right (fun hiY => disjoint_left.mp hd hi (hy hiY)),
      fun h => h.trans subset_union_left⟩
  simp [okay,Legal,hh]

theorem nested_cond (ht : 0 ≤ t) (hw : ∀ v, 0 < w v) (hu : ∀ v, 0 < u v)
    (hH : ranked H (B ∪ A) (k+d)) (hh : ∀ v ∈ A, 1 ≤ w v)
    (hb : Disjoint B (row m d))
    (hf : ∀ i ∈ row m d, u i = 1) (hs : S ⊆ B) :
    mean A w t (fun X => okay H (S ∪ X)) ≤
      blend t k (mean (row m d) u t (fun X => okay (nested H B m d) (S ∪ X))) := by
  let J := H.filter (fun E => E ∩ B ⊆ S)
  have hp (X : Finset ℕ) (hx : X ⊆ row m d) (F : Finset ℕ) (hF : F ∈ H)
      (h : pad B m d F ⊆ S ∪ X) : F ∈ J ∧ row m (d-(F ∩ B).card) ⊆ X := by
    obtain ⟨h₁,h₂⟩ := union_subset_iff.mp h
    constructor
    · exact mem_filter.mpr ⟨hF,fun i hi => (mem_union.mp (h₁ hi)).resolve_right
        (fun hil => disjoint_left.mp hb (mem_inter.mp hi).2 (hx hil))⟩
    exact fun i hi => (mem_union.mp (h₂ hi)).resolve_left
      (fun hil => disjoint_left.mp hb (hs hil) (row_mono m (Nat.sub_le _ _) hi))
  rcases J.eq_empty_or_nonempty with h|h
  · have ha : mean (row m d) u t (fun X => okay (nested H B m d) (S ∪ X)) = 1 := by
      refine Eq.trans ?_ (fixed (row m d) u t 1)
      apply Profile.same _ u t
      intro X hx
      rw [okay,if_pos]
      intro D hd hs'
      obtain ⟨F,hF,rfl⟩ := mem_image.mp hd
      have hm := (hp X hx F hF hs').1
      rw [h] at hm
      exact notMem_empty _ hm
    rw [ha,blend,mul_one,add_sub_cancel]
    refine le_trans (Profile.monotone ht (fun v _ => (hw v).le) ?_) (fixed A w t 1).le
    intro X _
    unfold okay
    split <;> norm_num
  obtain ⟨E,he,hmax⟩ := exists_max_image J (fun F => (F ∩ B).card) h
  obtain ⟨hE,hsub⟩ := mem_filter.mp he
  let U := row m (d-(E ∩ B).card)
  have ha : miss t (d-(E ∩ B).card) ≤
      mean (row m d) u t (fun X => okay (nested H B m d) (S ∪ X)) := by
    have heq := inside_edge (row_mono m (Nat.sub_le d (E ∩ B).card)) hf t
    rw [row_card] at heq
    rw [←heq]
    apply Profile.monotone ht (fun v _ => (hu v).le)
    intro X hx
    by_cases hL : Legal ({U} : Graph ℕ) X
    · have hL' : Legal (nested H B m d) (S ∪ X) := by
        intro D hd hD
        obtain ⟨F,hF,rfl⟩ := mem_image.mp hd
        obtain ⟨hj,hU⟩ := hp X hx F hF hD
        exact hL _ (mem_singleton_self U) ((row_mono m (Nat.sub_le_sub_left (hmax F hj) d)).trans hU)
      change okay {U} X ≤ _
      simp [okay,hL,hL']
    change okay {U} X ≤ _
    rw [okay,if_neg hL,okay]
    split <;> norm_num
  refine le_trans ?_ (blend_mono ht k ha)
  rw [blend_add]
  have hA : E \ B ⊆ A := fun v hv => (mem_union.mp ((hH E hE).2.1
    (mem_sdiff.mp hv).1)).resolve_left (mem_sdiff.mp hv).2
  have hS : E ⊆ S ∪ E \ B := (sdiff_union_inter E B).symm.subset.trans
    (union_subset subset_union_right (hsub.trans subset_union_left))
  apply conditional ht hw hh hE hS hA
  have hc := card_sdiff_add_card_inter E B
  have hk := (hH E hE).2.2
  omega

end
end Flagship.Containers.Routing.Precision.Heavy
