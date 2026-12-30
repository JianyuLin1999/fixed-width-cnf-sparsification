import SixMissing

/-!
# Four disjoint tests rule out a repeated word
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}

namespace Six
variable (a : Six V I)
variable {A B C D E F G H J K L P Q R S U X Y Z : Finset I} {i j k p q : I}

def aim : Fin 4 → Word := ![{0,1},{1,2},{2,3},{3,0}]

namespace Axes
variable {a : Six V I} {M : Fin 4 → Finset I} (c : a.Axes P M)
variable {d e f g : Fin 4} {x y o w : Word}
include c

theorem unique : Set.InjOn (word M) (P : Set I) := by
  intro i hi j hj he
  by_contra hn
  obtain ⟨h₀,_⟩ := c.repeat_zero hi hj hn he
  have ha (d) : aim d ∈ P.image (word M) := by
    by_contra h
    have h₂ := c.missing_point hi hj hn he (w:=aim d) (mem_sdiff.mpr ⟨mem_univ _,h⟩)
    rw [show ∀ d, (aim d).card = 2 by decide] at h₂
    omega
  choose t ht using fun d => mem_image.mp (ha d)
  let X (d) := P \ M d
  have hr (d) : a.row P (X d) := (a.mem_sides.mp (c.wide.opp (c.mem d))).1
  have hm (d e) : t d ∈ X e ↔ e ∉ aim d := by
    unfold X
    rw [mem_sdiff,← mem_word,(ht d).2]
    simp [(ht d).1]
  have h₁ (d) : t d ∈ P ∧ t d ∉ X d :=
    ⟨(ht d).1,fun h => (hm d d).mp h ((show ∀ d, d ∈ aim d by decide) d)⟩
  have h₂ (R) (_ : a.row P R) (d e) (hd : pays (X d) (t d) R)
      (he : pays (X e) (t e) R) : d = e := by
    have hd' : e ∈ aim d := by
      by_contra h
      exact disjoint_left.mp he.1 ((hm _ _).mpr h) hd.2
    have he' : d ∈ aim e := by
      by_contra h
      exact disjoint_left.mp hd.1 ((hm _ _).mpr h) he.2
    exact (show ∀ d e, e ∈ aim d → d ∈ aim e → d = e by decide) d e hd' he'
  have hs : ({i,j}:Finset I) ⊆ P := insert_subset hi (singleton_subset_iff.mpr hj)
  have h₃ (R) (hR : a.row P R) (d) (hd : pays (X d) (t d) R) :
      R ⊆ P \ {i,j} := by
    have hi' : i ∈ X d := mem_sdiff.mpr ⟨hi,by rw [← mem_word,h₀];simp⟩
    have hj' : j ∈ X d := mem_sdiff.mpr ⟨hj,by rw [← mem_word,← he,h₀];simp⟩
    intro k hk
    refine mem_sdiff.mpr ⟨hR.sub.1 hk,fun h => disjoint_left.mp hd.1 ?_ hk⟩
    exact (insert_subset hi' (singleton_subset_iff.mpr hj')) h
  have h := a.payments X t hr h₁ h₂ (fun R => R ⊆ P \ {i,j}) h₃
    (fun _ => False) (fun _ _ h => h.elim) (fun _ _ h => h.elim)
  have hu := a.support_cost (show P \ {i,j} ⊆ P from sdiff_subset)
  rw [Finset.sdiff_sdiff_eq_self hs] at hu
  linarith only [h,hu,c.wide.price,a.one (hs.trans c.wide.ground) (by simp [hn]),
    a.nn P (fun _ => False)]

theorem holes_size : (holes P M).card = 16 - P.card := by
  rw [holes,card_sdiff_of_subset (subset_univ _),all_words,card_image_of_injOn c.unique]

end Axes

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
