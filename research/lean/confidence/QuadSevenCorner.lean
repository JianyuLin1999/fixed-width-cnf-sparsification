import QuadSevenExtension

/-!
# Every central corner is incident to a marked side
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S L : Finset I}

open Seven SevenModel SevenStage

namespace SevenLocal
variable {g : Fin 7 → I} {i j : Fin 6} {k l : I} {v₀ : V} {p : Fin 7}

theorem containing (s : SevenLocal H W w f T P Q g) (hp : p ∈ centre)
    (hpr : g p ∈ R) (he : R.card ≤ 2) :
    ∃ i, p ∈ side i ∧ SevenStage.extended W f P Q g i ∧
      ∀ j ∈ nb p, g j ∈ R → j ∈ side i := by
  have h₀ : ∃ j ∈ insert p (nb p), ∀ l ∈ nb p, g l ∈ R → l = j := by
    by_cases h : ∃ j ∈ nb p, g j ∈ R
    · obtain ⟨j,hj,hj'⟩ := h
      refine ⟨j,mem_insert_of_mem hj,?_⟩
      intro l hl hl'
      by_contra hn
      have h₁ : p ≠ j := fun h => (centres _ hp).2 (h.symm ▸ hj)
      have h₂ : p ≠ l := fun h => (centres _ hp).2 (h.symm ▸ hl)
      have h₃ : ({g p,g j,g l} : Finset I) ⊆ R :=
        insert_subset hpr (insert_subset hj' (singleton_subset_iff.mpr hl'))
      have hh := (card_le_card h₃).trans he
      simp [s.model.inj.ne h₁,s.model.inj.ne h₂,s.model.inj.ne (Ne.symm hn)] at hh
    exact ⟨p,mem_insert_self _ _,fun l hl hl' => (h ⟨l,hl,hl'⟩).elim⟩
  obtain ⟨j,hj,hj'⟩ := h₀
  obtain ⟨i,l,hil,hi,hij,hl,hlj⟩ := two_sides p hp j hj
  rcases s.one_extended hil with hi'|hl'
  · exact ⟨i,hi,hi',fun _ h h' => (hj' _ h h').symm ▸ hij⟩
  exact ⟨l,hl,hl',fun _ h h' => (hj' _ h h').symm ▸ hlj⟩

theorem central (s : SevenLocal H W w f T P Q g) (hk : k ∈ P \ Q)
    (ht : ∀ x ∈ Q, ∃ R, RowAt f Q R ∧ x ∈ R ∧ through W f Q R k)
    (hp : p ∈ centre) : ∃ i, p ∈ side i ∧ through W f Q ((side i).image g) k := by
  by_contra! h
  obtain ⟨R,hr,hpr,ht'⟩ := ht (g p) (s.model.mem p)
  have he : R.card ≤ 2 := by
    by_contra! hh
    obtain ⟨i,rfl⟩ := s.model.cover _ hr hh
    exact h i ((s.model.image_mem _ _).mp hpr) ht'
  obtain ⟨i,hi,⟨l,hl,hl'⟩,hb⟩ := s.containing hp hpr he
  have hx := s.seven.fam.extend_charge s.row hl hk hl' (h i hi)
  let U := pool W f Q ((side i).image g) \ f k
  have hu : 3 + mass w U ≤ left W w f T Q := by
    refine s.model.spare s.seven s.pure hp ?_ ?_
    · intro v hv
      have hv' := (mem_sdiff.mp hv).1
      have hc := (mem_sdiff.mp hv').1
      exact mem_inter.mpr ⟨mem_filter.mpr
        ⟨(mem_core.mp hc).1,((s.model.rows i).neighbor hv').1⟩,
        core_in ((s.model.image_mem _ _).mpr hi) hc⟩
    intro j hj
    by_cases h : g j ∈ R
    · refine s.model.direct s.seven s.pure hp hj ?_
      intro v hv
      exact core_in ((s.model.image_mem _ _).mpr (hb j hj h)) (mem_sdiff.mp (mem_sdiff.mp hv).1).1
    refine (s.seven.fam.blocked ht' (mem_sdiff.mpr ⟨s.model.mem j,h⟩)).trans (s.seven.fam.mono ?_)
    intro v hv
    obtain ⟨hv,hvj⟩ := mem_sdiff.mp hv
    obtain ⟨hv,hvk⟩ := mem_inter.mp hv
    have hc := (mem_sdiff.mp hv).1
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr
      ⟨(mem_core.mp hc).1,(hr.neighbor hv).1⟩,core_in hpr hc⟩,
      fun h => (mem_sdiff.mp h).2 hvk⟩,hvj⟩
  linarith only [hu,hx,s.price,left_drop (W:=W) (w:=w) (T:=T) s.row (le_refl _)]

end SevenLocal

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
