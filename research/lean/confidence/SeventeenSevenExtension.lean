import SeventeenSevenFibre
import SeventeenOpposite

/-!
# External labels on the six sides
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

structure SevenStage (H : Graph V) (W : Finset V) (w : V → ℝ) (f : I → Finset V)
    (T : ℝ) (J Q : Finset I) (g : Fin 7 → I) : Prop where
  fail : Failure W w f T J 4
  pure : ∀ i, Pure H W w T (f i)
  count : J.card = 17
  price : left W w f T J < 5
  maxRow : ∀ R, RowAt f J R → R.card ≤ 7
  row : RowAt f J Q
  seven : Seven W w f T Q
  model : SevenModel f Q g

namespace SevenStage
variable {g : Fin 7 → I} {i j : Fin 6} {k : I} {v₀ u₀ : V}

theorem unique (s : SevenStage H W w f T J Q g)
    (hv : v₀ ∈ fibre W f Q g i) (hu : u₀ ∈ fibre W f Q g i)
    (he : ¬ omissions f J v₀ ⊆ Q) (hf : ¬ omissions f J u₀ ⊆ Q) :
    omissions f J v₀ = omissions f J u₀ := by
  obtain ⟨hv,h₁⟩ := mem_filter.mp hv
  obtain ⟨hu,h₂⟩ := mem_filter.mp hu
  exact s.fail.unique_extension s.pure s.price s.row
    (show 3 ≤ ((side i).image g).card by rw [card_image_of_injective _ s.model.inj]; exact (side_size _).1)
    (s.model.rows i).sub.ne (mem_filter.mp (living_sub s.row.sub.1 hv)).2
    (mem_filter.mp (living_sub s.row.sub.1 hu)).2
    ((omissions_inside s.row.sub.1 v₀).symm.trans h₁)
    ((omissions_inside s.row.sub.1 u₀).symm.trans h₂) he hf

theorem not_pure (s : SevenStage H W w f T J Q g)
    (hn : i ≠ j) {U X : Finset V}
    (hu : U ⊆ fibre W f Q g i) (hx : X ⊆ fibre W f Q g j)
    (hU : 1/2 < mass w U) (hX : 1/2 < mass w X)
    (pu : ∀ v ∈ U, omissions f J v ⊆ Q) (px : ∀ v ∈ X, omissions f J v ⊆ Q) :
    False := by
  have h := s.fail.short_union s.count s.row.sub.1 (by rw [s.seven.size];decide)
  have hs : U ∪ X ⊆ (living W f J).filter (fun v => omissions f J v ⊆ Q) := by
    intro v hv
    rcases mem_union.mp hv with hh|hh
    · exact mem_filter.mpr ⟨living_sub s.row.sub.1 (mem_filter.mp (hu hh)).1,pu v hh⟩
    exact mem_filter.mpr ⟨living_sub s.row.sub.1 (mem_filter.mp (hx hh)).1,px v hh⟩
  have hh := (s.seven.fam.mono hs).trans_lt h
  have hd := ((s.model.fibre_disjoint hn).mono_left hu).mono_right hx
  rw [mass,sum_union hd] at hh
  unfold mass at hU hX
  linarith only [hU,hX,hh]

def extended (W : Finset V) (f : I → Finset V) (J Q : Finset I) (g : Fin 7 → I)
    (i : Fin 6) : Prop := ∃ k ∈ J \ Q, through W f Q ((side i).image g) k

theorem one_extended (s : SevenStage H W w f T J Q g) (hn : i ≠ j) :
    extended W f J Q g i ∨ extended W f J Q g j := by
  have pure (i) (h : ¬ extended W f J Q g i) (v) (hv : v ∈ fibre W f Q g i) :
      omissions f J v ⊆ Q := by
    by_contra hu
    obtain ⟨l,hl,hl'⟩ := not_subset.mp hu
    obtain ⟨hl,hlv⟩ := mem_omissions.mp hl
    exact h ⟨l,mem_sdiff.mpr ⟨hl,hl'⟩,v,(mem_filter.mp hv).1,(mem_filter.mp hv).2,hlv⟩
  have mass_lb (i) : 1/2 < mass w (fibre W f Q g i) := by
    linarith only [s.model.fibre_price s.seven s.pure i,s.seven.low]
  by_contra! h
  exact s.not_pure hn Subset.rfl Subset.rfl (mass_lb i) (mass_lb j) (pure i h.1) (pure j h.2)

theorem through_pure (s : SevenStage H W w f T J Q g) (hk : k ∈ J \ Q)
    (h : through W f Q ((side i).image g) k)
    (v) (hv : v ∈ fibre W f Q g i ∩ f k) : omissions f J v ⊆ Q := by
  obtain ⟨u,hu,he,hh⟩ := h
  obtain ⟨hv,hv'⟩ := mem_inter.mp hv
  have hku : k ∈ omissions f J u := mem_omissions.mpr ⟨(mem_sdiff.mp hk).1,hh⟩
  by_contra h
  have hh := s.unique hv (mem_filter.mpr ⟨hu,he⟩) h (fun h => (mem_sdiff.mp hk).2 (h hku))
  exact (mem_omissions.mp (hh.symm ▸ hku : k ∈ omissions f J v)).2 hv'

theorem no_opposites (s : SevenStage H W w f T J Q g) (hk : k ∈ J \ Q)
    (h : through W f Q ((side i).image g) k)
    (h' : through W f Q ((side (Seven.opposite i)).image g) k) : False := by
  have h₀ : ∀ i, Seven.opposite (Seven.opposite i) = i ∧ i ≠ Seven.opposite i := by decide
  have h₁ := s.model.fibre_blocked s.seven s.pure i h'
  have h₂ := s.model.fibre_blocked s.seven s.pure (Seven.opposite i)
    (k:=k) (by rw [(h₀ i).1];exact h)
  exact s.not_pure (h₀ i).2 inter_subset_left inter_subset_left
    (by linarith only [h₁,s.seven.low]) (by linarith only [h₂,s.seven.low])
    (s.through_pure hk h) (s.through_pure hk h')

end SevenStage

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
