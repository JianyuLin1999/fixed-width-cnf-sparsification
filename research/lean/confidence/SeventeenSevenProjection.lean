import SeventeenSevenAxes

/-!
# Projection of an extended four-side onto the opposite row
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
variable {g' : Fin 7 → I} {i : Fin 6}

theorem project (s : SevenStage H W w f T J Q g)
    (hd : Disjoint Q P) (hu : ∀ R, RowAt f J R → Disjoint P R → 5 ≤ R.card → R = Q)
    (hk : k ∈ J \ (Q ∪ P)) (hr : RowAt f J R) (hR : k ∈ R) (he : (Q ∩ R).card = 4) :
    (P ∩ R).Nonempty ∧ (P ∩ R).card ≤ 2 := by
  have hkn : k ∉ Q ∪ P := (mem_sdiff.mp hk).2
  have hs : insert k ((Q ∩ R) ∪ (P ∩ R)) ⊆ R :=
    insert_subset hR (union_subset inter_subset_right inter_subset_right)
  have hkn' : k ∉ (Q ∩ R) ∪ (P ∩ R) := by
    rw [←union_inter_distrib_right]
    exact fun h => hkn (mem_inter.mp h).1
  have hh := card_le_card hs
  rw [card_insert_of_notMem hkn',card_union_of_disjoint
    ((hd.mono_left inter_subset_left).mono_right inter_subset_left),he] at hh
  refine ⟨?_,by have := s.maxRow R hr;omega⟩
  by_contra! h
  have hq := hu R hr (disjoint_iff_inter_eq_empty.mpr h) (by omega)
  exact hkn (mem_union_left _ (hq ▸ hR))

theorem project_price (s : SevenStage H W w f T J Q g) (t : SevenStage H W w f T J P g')
    (hd : Disjoint Q P) (hu : ∀ R, RowAt f J R → Disjoint P R → 5 ≤ R.card → R = Q)
    (hk : k ∈ J \ (Q ∪ P)) (hi : i ∈ axes) (ht : through W f Q ((side i).image g) k) :
    mass w (fibre W f Q g i \ f k) < 2/7 := by
  obtain ⟨v,hv,hv',hvk⟩ := ht
  have hr := (mem_filter.mp (living_sub s.row.sub.1 hv)).2
  have hR : k ∈ omissions f J v := mem_omissions.mpr ⟨(mem_sdiff.mp hk).1,hvk⟩
  have he : (Q ∩ omissions f J v).card = 4 := by
    rw [←omissions_inside s.row.sub.1,hv',card_image_of_injective _ s.model.inj,axes_card i hi]
  obtain ⟨⟨j,hj⟩,hs⟩ := s.project hd hu hk hr hR he
  have hj' : j ∈ univ.image g' := t.model.image.symm ▸ (mem_inter.mp hj).1
  obtain ⟨x,_,rfl⟩ := mem_image.mp hj'
  have hkq : k ∉ Q := fun h => (mem_sdiff.mp hk).2 (mem_union_left _ h)
  have hsub : fibre W f Q g i \ f k ⊆ tiny W f P (g' x) := by
    intro u hu
    obtain ⟨hu,huk⟩ := mem_sdiff.mp hu
    have hku : k ∈ omissions f J u := mem_omissions.mpr ⟨(mem_sdiff.mp hk).1,huk⟩
    have hh := s.unique hu (mem_filter.mpr ⟨hv,hv'⟩) (fun h => hkq (h hku)) (fun h => hkq (h hR))
    have he' : omissions f P u = P ∩ omissions f J v :=
      (omissions_inside t.row.sub.1 u).trans (congrArg (P ∩ ·) hh)
    have hm : (omissions f P u).card ≤ 2 := he'.symm ▸ hs
    have hx : g' x ∈ omissions f P u := he'.symm ▸ hj
    have hrow : RowAt f P (omissions f P u) := by
      refine ⟨⟨filter_subset _ _,?_⟩,⟨g' x,hx⟩,u,rfl⟩
      intro h
      have := card_le_card h
      rw [t.seven.size] at this
      omega
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hu).1).1,hrow⟩,hm,hx⟩
  linarith only [s.fail.fam.mono hsub,t.model.small_price t.seven x,t.price_bound]

theorem pure_lb (s : SevenStage H W w f T J Q g) (t : SevenStage H W w f T J P g')
    (hd : Disjoint Q P) (hu : ∀ R, RowAt f J R → Disjoint P R → 5 ≤ R.card → R = Q)
    (hk : k ∈ J \ (Q ∪ P)) (hi : i ∈ axes) (ht : through W f Q ((side i).image g) k) :
    1/2 < mass w (fibre W f Q g i ∩ f k) := by
  have hh : mass w (fibre W f Q g i \ f k) + mass w (fibre W f Q g i ∩ f k) =
      mass w (fibre W f Q g i) := by
    rw [mass,mass,←sum_union (disjoint_sdiff_self_right.symm.mono_right inter_subset_right),
      sdiff_union_inter]
    rfl
  linarith only [hh,s.model.fibre_price s.seven s.pure i,s.price_bound,
    s.project_price t hd hu hk hi ht]

end SevenStage

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
