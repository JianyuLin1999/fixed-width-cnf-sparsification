import SeventeenSevenStar

/-!
# Sharpening the bound at a label of weight two
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S L : Finset I}

open Seven
namespace SevenModel
variable {g : Fin 7 → I} {p j l x : Fin 7}
variable {U : Finset V}

theorem direct (b : SevenModel f Q g) (a : Seven W w f T Q)
    (ho : ∀ i, Pure H W w T (f i)) (hp : p ∈ centre) (hj : j ∈ nb p)
    (hu : ∀ v ∈ U, v ∈ f (g j)) :
    1 ≤ mass w (((living W f Q ∩ f (g p)) \ U) \ f (g j)) := by
  have hn : p ≠ j := fun h => (centres p hp).2 (h.symm ▸ hj)
  refine (a.sep _ (b.mem p) _ (b.mem j) (b.inj.ne hn)).le.trans (a.fam.mono ?_)
  intro v hv
  obtain ⟨hp',hj'⟩ := mem_sdiff.mp hv
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨(ho _).1 hp',
    ⟨filter_subset _ _,fun h => (mem_omissions.mp (h (b.mem p))).2 hp'⟩,
    ⟨_,mem_omissions.mpr ⟨b.mem j,hj'⟩⟩,v,rfl⟩,hp'⟩,fun h => hj' (hu _ h)⟩,hj'⟩

theorem tip_price (b : SevenModel f Q g) (a : Seven W w f T Q)
    (ho : ∀ i, Pure H W w T (f i)) (hx : x ∈ tip) :
    3 + mass w (tiny W f Q (g x)) ≤ left W w f T Q := by
  have aux (j t) (hj : x ≠ j) (h₁ : t ≠ x) (h₂ : t ≠ j)
      (h₃ : ∀ i, t ∈ side i → x ∈ side i ∨ j ∈ side i) (v) (hv : v ∈ tiny W f Q (g x)) :
      v ∈ f (g j) := by
    obtain ⟨hv,hc,hi⟩ := mem_filter.mp hv
    by_contra hn
    have hk : g j ∈ omissions f Q v := mem_omissions.mpr ⟨b.mem _,hn⟩
    have he : ({g x,g j} : Finset I) = omissions f Q v :=
      eq_of_subset_of_card_le (insert_subset hi (singleton_subset_iff.mpr hk))
        (by rw [card_pair (b.inj.ne hj)];omega)
    exact b.no_pair a (mem_filter.mp hv).2 hi hk
      (by rw [←he];simp [b.inj.ne h₁,b.inj.ne h₂]) h₃
  obtain ⟨hp,hn,hm⟩ := tips x hx
  have hf : ∀ x ∈ tip, ∃ t, t ≠ x ∧ t ≠ away x ∧
      ∀ i, t ∈ side i → x ∈ side i ∨ away x ∈ side i := by decide
  obtain ⟨t,h₁,h₂,h₃⟩ := hf x hx
  refine b.spare a ho hp (fun v hv => mem_inter.mpr
    ⟨(mem_filter.mp hv).1,aux _ t hn h₁ h₂ h₃ v hv⟩) ?_
  intro j hj
  obtain ⟨u,hu,huj,ht⟩ := tip_meet x hx j hj
  exact b.direct a ho hp hj (aux j u (fun h => hm (h.symm ▸ hj)) hu huj ht)

theorem side_donor (b : SevenModel f Q g) (i : Fin 6) (hr : RowAt f Q R)
    (hd : Disjoint ((side (Seven.opposite i)).image g) R) :
    R ⊆ (side i).image g := by
  intro l hl
  have hx : l ∈ univ.image g := b.image.symm ▸ hr.sub.1 hl
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  rw [b.image_mem]
  by_contra hh
  exact disjoint_left.mp hd ((b.image_mem _ _).mpr (by rw [opposite_side]; simp [hh])) hl

theorem side_out (b : SevenModel f Q g) (i : Fin 6) (hx : x ∈ side i) :
    g x ∈ Q \ (side (Seven.opposite i)).image g := by
  refine mem_sdiff.mpr ⟨b.mem x,?_⟩
  rw [b.image_mem,opposite_side]
  exact fun h => (mem_sdiff.mp h).2 hx

end SevenModel

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
