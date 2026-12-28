import QuadSevenPure

/-!
# External labels through the sides of a punctured cube
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S L : Finset I}

structure SevenLocal (H : Graph V) (W : Finset V) (w : V → ℝ) (f : I → Finset V)
    (T : ℝ) (P Q : Finset I) (g : Fin 7 → I) : Prop where
  pure : ∀ i, Pure H W w T (f i)
  price : left W w f T P < 5
  row : RowAt f P Q
  short : mass w ((living W f P).filter fun v => omissions f P v ⊂ Q) < 1
  seven : Seven W w f T Q
  model : SevenModel f Q g

open Seven SevenModel SevenStage

namespace SevenLocal
variable {g : Fin 7 → I} {i j : Fin 6} {k l : I} {v₀ : V} {p : Fin 7}

theorem internal (s : SevenLocal H W w f T P Q g) (hk : k ∈ P \ Q)
    (ht : through W f Q ((side i).image g) k)
    (hv : v₀ ∈ fibre W f Q g i) (hw : v₀ ∈ f k) : omissions f P v₀ ⊆ Q := by
  by_contra hs
  obtain ⟨l,hl,hl'⟩ := not_subset.mp hs
  obtain ⟨hv,hh⟩ := mem_filter.mp hv
  have hr := (mem_filter.mp (living_sub s.row.sub.1 hv)).2
  have hp := s.model.rows i
  obtain ⟨j,hj,hj'⟩ := hp.some_out
  have h₁ := s.seven.fam.outside_charge s.row (mem_sdiff.mpr ⟨hr.sub.1 hl,hl'⟩) hk hr hl
    (fun h => (mem_omissions.mp h).2 hw) ((omissions_inside s.row.sub.1 v₀).symm.trans hh)
  let D := pool W f Q ((side i).image g)
  have h₂ : 1 ≤ mass w (D ∩ f k) :=
    (s.seven.fam.blocked ht (mem_sdiff.mpr ⟨hj,hj'⟩)).trans (s.seven.fam.mono sdiff_subset)
  have h₃ : mass w (D \ f k) + mass w (D ∩ f k) = extra W w f Q ((side i).image g) := by
    rw [mass,mass,←sum_union (disjoint_sdiff_self_right.symm.mono_right inter_subset_right),
      sdiff_union_inter]
    rfl
  have ha : 3 ≤ ((side i).image g).card := by
    rw [card_image_of_injective _ s.model.inj]
    exact (side_size i).1
  linarith only [s.price,h₁,h₂,h₃,s.seven.three _ hp.sub.1 ha,
    left_drop (W:=W) (w:=w) (T:=T) s.row (le_refl _),
    left_drop (W:=W) (w:=w) (T:=T) hp (le_refl _)]

theorem one_extended (s : SevenLocal H W w f T P Q g) (hn : i ≠ j) :
    SevenStage.extended W f P Q g i ∨ SevenStage.extended W f P Q g j := by
  have bound (i) (h : ¬ SevenStage.extended W f P Q g i) :
      1/2 < mass w (octShort W f P Q ((side i).image g)) := by
    have hh : 1/2 < mass w (fibre W f Q g i) := by
      linarith only [s.model.fibre_price s.seven s.pure i,s.seven.low]
    refine hh.trans_le (s.seven.fam.mono ?_)
    intro v hv
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨hv,he,?_⟩
    by_contra hu
    obtain ⟨l,hl,hl'⟩ := not_subset.mp hu
    obtain ⟨hl,hlv⟩ := mem_omissions.mp hl
    exact h ⟨l,mem_sdiff.mpr ⟨hl,hl'⟩,v,hv,he,hlv⟩
  by_contra! h
  have hh := s.seven.fam.corner_short s.short s.row (fun e => hn (s.model.unique_side e))
  linarith only [hh,bound _ h.1,bound _ h.2]

theorem no_opposites (s : SevenLocal H W w f T P Q g) (hk : k ∈ P \ Q)
    (h : through W f Q ((side i).image g) k)
    (h' : through W f Q ((side (Seven.opposite i)).image g) k) : False := by
  have h₀ : ∀ i, Seven.opposite (Seven.opposite i) = i ∧ i ≠ Seven.opposite i := by decide
  have bound (i) (h : through W f Q ((side i).image g) k)
      (h' : through W f Q ((side (Seven.opposite i)).image g) k) :
      1/2 < mass w (octShort W f P Q ((side i).image g)) := by
    have hh : 1/2 < mass w (fibre W f Q g i ∩ f k) := by
      linarith only [s.model.fibre_blocked s.seven s.pure i h',s.seven.low]
    refine hh.trans_le (s.seven.fam.mono ?_)
    intro v hv
    obtain ⟨hv,hv'⟩ := mem_inter.mp hv
    exact mem_filter.mpr ⟨(mem_filter.mp hv).1,(mem_filter.mp hv).2,s.internal hk h hv hv'⟩
  have hh := s.seven.fam.corner_short s.short s.row (fun e => (h₀ i).2 (s.model.unique_side e))
  linarith only [hh,bound i h h',bound _ h' (by rw [(h₀ i).1];exact h)]

end SevenLocal

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
