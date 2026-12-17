import FreeChoice

/-!
# A cover using singletons and strict subedges at the stopping rank
-/
namespace Flagship.Containers.Fragments
open Finset Function
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G T : Graph V} {X Y F D E Q : Finset V}
variable {q w : V → ℝ} {b t z a : ℝ} {k r n : ℕ}


def Covers (G H : Graph V) : Prop :=
  (∀ E ∈ H, ∃ F ∈ G, F ⊆ E) ∧ (∀ F ∈ G, F.Nonempty ∧ ∃ E ∈ H, F ⊆ E)

def pins (X : Finset V) : Graph V := X.image fun v => {v}

theorem extend (he : ∀ E ∈ H, E.Nonempty) (hx : X ∈ hull H)
    (hg : Covers G (small H r X)) : Covers ((pins X ∪ big H r X) ∪ G) H := by
  have lift : ∀ F ∈ live H X, ∃ E ∈ H, F ⊆ E := by
    intro F hf
    obtain ⟨E,hE,rfl⟩ := (lives hf).1
    exact ⟨E,hE,sdiff_subset⟩
  constructor
  · intro E hE
    by_cases hh : E ⊆ X
    · obtain ⟨v,hv⟩ := he E hE
      exact ⟨{v}, mem_union_left _ (mem_union_left _
        (mem_image.mpr ⟨v,hh hv,rfl⟩)), singleton_subset_iff.mpr hv⟩
    obtain ⟨F,hf,hsub⟩ := trim_cover (tails H X) (E \ X)
      (is_tail.mpr ⟨⟨E,hE,rfl⟩, sdiff_nonempty.mpr hh⟩)
    rcases le_or_gt F.card (r/2) with hl|hl
    · obtain ⟨D,hd,hs⟩ := hg.1 F (mem_filter.mpr ⟨hf,hl⟩)
      exact ⟨D, mem_union_right _ hd, (hs.trans hsub).trans sdiff_subset⟩
    · exact ⟨F, mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hf,hl⟩)),
        hsub.trans sdiff_subset⟩
  · intro F hF
    rcases mem_union.mp hF with hf|hf
    · rcases mem_union.mp hf with hf|hf
      · obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
        obtain ⟨E,hE,hm,-⟩ := in_hull.mp hx v hv
        exact ⟨singleton_nonempty _, E,hE,singleton_subset_iff.mpr hm⟩
      · exact ⟨(lives (big_live hf)).2, lift _ (big_live hf)⟩
    obtain ⟨hn,E,hE,hsub⟩ := hg.2 F hf
    obtain ⟨D,hd,hs⟩ := lift _ (mem_filter.mp hE).1
    exact ⟨hn,D,hd,hsub.trans hs⟩

theorem subadd (hq : ∀ v, 0 ≤ q v) (G H : Graph V) :
    price q (G ∪ H) ≤ price q G + price q H := by
  unfold price
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => prod_nonneg fun v _ => hq v)

theorem price_pins (hw : ∀ v, q v ≤ 1 / 2) (X : Finset V) :
    price q (pins X) ≤ X.card / 2 := by
  have hi : Set.InjOn (fun v : V => ({v} : Finset V)) (X : Set V) := by
    intro v _ u _ hv
    simpa using hv
  unfold price pins
  rw [sum_image hi]
  simp only [prod_singleton]
  calc
    _ ≤ ∑ _v ∈ X, (1:ℝ)/2 := sum_le_sum fun v _ => hw v
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

end
end Flagship.Containers.Fragments
