import SeventeenSevenExtension

/-!
# Replacing witnesses at a central label
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S L : Finset I}

open Seven SevenModel
namespace SevenStage
variable {g : Fin 7 → I} {k : I} {p j l : Fin 7}

theorem one_exception (s : SevenStage H W w f T J Q g) (hp : p ∈ centre)
    (hu : ∀ i, p ∈ side i → ¬ through W f Q ((side i).image g) k)
    (hx : ((living W f Q \ f k) \ f (g p)).Nonempty) :
    ∃ j ∈ insert p (nb p), (∀ v ∈ (living W f Q \ f k) \ f (g p), v ∉ f (g j)) ∧
      ∀ l ∈ nb p, l ≠ j → ∃ v ∈ (living W f Q \ f k) \ f (g p), v ∈ f (g l) := by
  let X := (living W f Q \ f k) \ f (g p)
  have hs (v) (hv : v ∈ X) : (omissions f Q v).card ≤ 2 := by
    obtain ⟨hv,hp'⟩ := mem_sdiff.mp hv
    obtain ⟨hv,hk⟩ := mem_sdiff.mp hv
    by_contra! h
    obtain ⟨i,hi⟩ := s.model.cover _ (mem_filter.mp hv).2 h
    have hm : g p ∈ (side i).image g := hi.symm ▸ mem_omissions.mpr ⟨s.model.mem _,hp'⟩
    exact hu i ((s.model.image_mem _ _).mp hm) ⟨v,hv,hi.symm,hk⟩
  by_cases he : ∃ j ∈ nb p, ∀ v ∈ X, v ∉ f (g j)
  · obtain ⟨j,hj,he⟩ := he
    refine ⟨j,mem_insert_of_mem hj,he,?_⟩
    intro l hl hn
    by_contra! hu
    obtain ⟨v,hv⟩ := hx
    have h₁ : p ≠ j := fun h => (centres _ hp).2 (h.symm ▸ hj)
    have h₂ : p ≠ l := fun h => (centres _ hp).2 (h.symm ▸ hl)
    have h₃ : ({g p,g j,g l} : Finset I) ⊆ omissions f Q v := by
      exact insert_subset (mem_omissions.mpr ⟨s.model.mem _,(mem_sdiff.mp hv).2⟩)
        (insert_subset (mem_omissions.mpr ⟨s.model.mem _,he v hv⟩)
          (singleton_subset_iff.mpr (mem_omissions.mpr ⟨s.model.mem _,hu v hv⟩)))
    have hh := (card_le_card h₃).trans (hs v hv)
    simp [s.model.inj.ne h₁,s.model.inj.ne h₂,s.model.inj.ne hn.symm] at hh
  push Not at he
  exact ⟨p,mem_insert_self _ _,fun _ hv => (mem_sdiff.mp hv).2,fun l hl _ => he l hl⟩

theorem replacement (s : SevenStage H W w f T J Q g) (hp : p ∈ centre)
    (hu : ∀ v ∈ (living W f Q \ f k) \ f (g p), v ∉ f (g j))
    (hs : ∀ l ∈ nb p, l ≠ j → ∃ v ∈ (living W f Q \ f k) \ f (g p), v ∈ f (g l)) :
    3 + mass w ((living W f Q \ f k) ∩ f (g j)) ≤ left W w f T Q := by
  refine s.model.spare s.seven s.pure hp ?_ ?_
  · intro v hv
    obtain ⟨hv,hj⟩ := mem_inter.mp hv
    exact mem_inter.mpr ⟨(mem_sdiff.mp hv).1,by_contra fun h =>
      hu v (mem_sdiff.mpr ⟨hv,h⟩) hj⟩
  intro l hl
  by_cases he : l = j
  · subst l
    exact s.model.direct s.seven s.pure hp hl fun _ hv => (mem_inter.mp hv).2
  obtain ⟨v,hv,hvl⟩ := hs l hl he
  obtain ⟨hv,hvp⟩ := mem_sdiff.mp hv
  obtain ⟨hv,hvk⟩ := mem_sdiff.mp hv
  have hr := (mem_filter.mp hv).2
  have hm := s.fail.fam.blocked (show through W f Q (omissions f Q v) k from ⟨v,hv,rfl,hvk⟩)
    (mem_sdiff.mpr ⟨s.model.mem l, fun h => (mem_omissions.mp h).2 hvl⟩)
  refine hm.trans (s.fail.fam.mono ?_)
  intro u huu
  obtain ⟨hu,hul⟩ := mem_sdiff.mp huu
  obtain ⟨hu,huk⟩ := mem_inter.mp hu
  have hc := (mem_sdiff.mp hu).1
  have hu' : u ∈ living W f Q := mem_filter.mpr ⟨(mem_core.mp hc).1,(hr.neighbor hu).1⟩
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_inter.mpr
    ⟨hu',core_in (mem_omissions.mpr ⟨s.model.mem p,hvp⟩) hc⟩,
    fun h => (mem_sdiff.mp (mem_inter.mp h).1).2 huk⟩,hul⟩

end SevenStage

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
