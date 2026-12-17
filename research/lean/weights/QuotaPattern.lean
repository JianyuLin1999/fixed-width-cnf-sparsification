import QuotaClasses

/-!
# The system on count levels has rank bounded by the number of classes met
-/
namespace Flagship.Containers.Routing.Profile
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {labels : Finset J} {Outer : Graph J} {cost : J → ℝ} {source : Finset V → Finset J}
variable {keys : Finset I} {pool : I → Finset V} {tags : I → Finset J}
variable {emit : I → Finset V → Finset J} {o e₀ : I} {σ : J → I} {ρ : J → Graph V}
variable {area : J → Finset V} {C : Graph J}

def level (L q : ℝ) (π : V → I) (W E : Finset V) (o : I) :=
  max (cutAt L q (part π W o).card) (part π E o).card

def pattern (L q : ℝ) (π : V → I) (W E : Finset V) :=
  (E.image π).image fun o => (o,level L q π W E o)

def shapes (L q : ℝ) (π : V → I) (W : Finset V) (H : Graph V) :=
  H.image (pattern L q π W)

omit [DecidableEq V] in
theorem pattern_rank (hm : Model H W π d) (hL : 1 ≤ L) (hq : 0 < q)
    (ht : 1024*L^3*q ≤ 1) :
    ranked (shapes L q π W H) ((W.image π).biUnion (menu L q (part π W))) d := by
  intro S hs
  obtain ⟨E,he,rfl⟩ := mem_image.mp hs
  obtain ⟨hn,hw⟩ := hm.based _ he
  refine ⟨(hn.image π).image _,?_,card_image_le.trans (hm.few E he)⟩
  intro v hv
  obtain ⟨o,ho,rfl⟩ := mem_image.mp hv
  have hw' : o ∈ W.image π := image_subset_image hw ho
  have hh := card_pos.mpr (part_filled.mpr hw')
  exact mem_biUnion.mpr ⟨o,hw',menu_mem.mpr ⟨rfl,le_max_left _ _,
    max_le (small_cut hL hq ht hh) (card_le_card (part_mono hw π o))⟩⟩

omit [DecidableEq V] in
theorem pattern_once (H : Graph V) (W : Finset V) (π : V → I) (L q : ℝ) (o : I) :
    Once (shapes L q π W H) (menu L q (part π W) o) := by
  intro S hs v hv hw u hu hx
  obtain ⟨E,he,rfl⟩ := mem_image.mp hs
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  obtain ⟨j,_,rfl⟩ := mem_image.mp hu
  have eq : i = j := (menu_mem.mp hw).1.trans (menu_mem.mp hx).1.symm
  rw [eq]

theorem pattern_valid (hm : Model H W π d) (hx : X ⊆ W) (hl : Legal H X) (L q : ℝ) :
    Legal (shapes L q π W H) (readout (W.image π) (part π W) (see L q (part π W)) X) := by
  intro S hs h
  obtain ⟨E,he,rfl⟩ := mem_image.mp hs
  apply hm.full E he X hx _ hl
  intro o
  by_cases ho : o ∈ E.image π
  · obtain ⟨i,_,hv⟩ := mem_biUnion.mp (h (mem_image_of_mem _ ho))
    obtain ⟨hw,hu⟩ := mem_filter.mp hv
    have hio : o = i := (menu_mem.mp hw).1
    subst i
    rw [part_inter hx] at hu
    exact (le_max_right _ _).trans hu
  · rw [not_nonempty_iff_eq_empty.mp (mt part_filled.mp ho),card_empty];exact Nat.zero_le _

end
end Flagship.Containers.Routing.Profile
