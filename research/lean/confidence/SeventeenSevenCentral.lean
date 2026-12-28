import SeventeenSevenReplacement

/-!
# Central labels are carried by a side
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

theorem central (s : SevenStage H W w f T J Q g)
    (hP : RowAt f J P) (hd : Disjoint Q P) (he : 5 ≤ P.card)
    (hk : k ∈ J \ (Q ∪ P)) (hp : p ∈ centre) :
    ∃ i, p ∈ side i ∧ through W f Q ((side i).image g) k := by
  by_contra! h
  have hx : extra W w f J P < 2 := by
    by_contra! h'
    have hh := s.fail.prior (by decide : 0 < 2) hP.sub.1 hP.ne
      (left_drop hP (by push_cast;exact h'))
    rw [s.count] at hh
    omega
  have hm := s.fail.through_mass s.count hP s.row (by rw [s.seven.size];decide) hd.symm
    (by rwa [union_comm] : k ∈ J \ (P ∪ Q)) (s.model.mem p)
  have hn : ((living W f Q \ f k) \ f (g p)).Nonempty := by
    by_contra! h'
    rw [h',mass,sum_empty] at hm
    linarith only [hm,hx]
  obtain ⟨j,hj,hv,hs⟩ := s.one_exception hp h hn
  have hb := s.replacement hp hv hs
  have h₀ : ∃ i, p ∈ side i ∧ j ∈ side i ∧ extended W f J Q g i := by
    obtain ⟨i,l,hil,hi,hij,hl,hlj⟩ := two_sides p hp j hj
    rcases s.one_extended hil with hi'|hl'
    · exact ⟨i,hi,hij,hi'⟩
    exact ⟨l,hl,hlj,hl'⟩
  obtain ⟨i,hi,hij,l,hl,hh⟩ := h₀
  have hkq : k ∈ J \ Q := mem_sdiff.mpr
    ⟨(mem_sdiff.mp hk).1,fun h' => (mem_sdiff.mp hk).2 (mem_union_left _ h')⟩
  have hlb := s.fail.fam.extend_charge s.row hl hkq hh (h i hi)
  have hsub : pool W f Q ((side i).image g) \ f k ⊆ (living W f Q \ f k) ∩ f (g j) := by
    intro v hv
    obtain ⟨hv,hk'⟩ := mem_sdiff.mp hv
    have hc := (mem_sdiff.mp hv).1
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨(mem_core.mp hc).1,((s.model.rows i).neighbor hv).1⟩,hk'⟩,
      core_in ((s.model.image_mem _ _).mpr hij) hc⟩
  linarith only [hb,hlb.trans (s.fail.fam.mono hsub),s.price,
    left_drop (T:=T) (W:=W) (w:=w) s.row (le_refl _)]

end SevenStage

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
