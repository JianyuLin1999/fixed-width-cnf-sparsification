import SeventeenSevenCorner

/-!
# Three disjoint directed demands and a spare set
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

theorem no_pair (b : SevenModel f Q g) (a : Seven W w f T Q)
    (hr : RowAt f Q R) (hj : g j ∈ R) (hl : g l ∈ R) (hp : g p ∉ R)
    (hm : ∀ i, p ∈ side i → j ∈ side i ∨ l ∈ side i) : False := by
  have hh := a.fam.row_pay hr (mem_sdiff.mpr ⟨b.mem p,hp⟩)
  have hu : 1 ≤ mass w (tiny W f Q (g p)) := by
    refine hh.trans (a.fam.mono ?_)
    intro v hv
    obtain ⟨hv,hd,hp'⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨hv,?_,hp'⟩
    by_contra! hs
    obtain ⟨i,hi⟩ := b.cover _ (mem_filter.mp hv).2 hs
    rw [←hi,b.image_mem] at hp'
    rw [←hi] at hd
    rcases hm i hp' with h|h
    · exact disjoint_left.mp hd hj ((b.image_mem _ _).mpr h)
    exact disjoint_left.mp hd hl ((b.image_mem _ _).mpr h)
  linarith only [hu,b.small_price a p,a.low]

theorem no_two (b : SevenModel f Q g) (a : Seven W w f T Q)
    (hr : RowAt f Q R) (hp : p ∈ centre) (hh : g p ∉ R)
    (hj : j ∈ nb p) (hl : l ∈ nb p) (hj' : g j ∈ R) (hl' : g l ∈ R) : j = l := by
  by_contra hn
  have ha : ∀ p ∈ centre, ∀ j ∈ nb p, ∀ l ∈ nb p, j ≠ l →
      ∀ i, p ∈ side i → j ∈ side i ∨ l ∈ side i := by decide
  exact b.no_pair a hr hj' hl' hh (ha p hp j hj l hl hn)

theorem spare (b : SevenModel f Q g) (a : Seven W w f T Q)
    (ho : ∀ i, Pure H W w T (f i)) (hp : p ∈ centre)
    (hu : U ⊆ living W f Q ∩ f (g p))
    (ht : ∀ j ∈ nb p, 1 ≤ mass w (((living W f Q ∩ f (g p)) \ U) \ f (g j))) :
    3 + mass w U ≤ left W w f T Q := by
  let D := (living W f Q ∩ f (g p)) \ U
  have hs : (nb p).image g ⊆ Q := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact b.mem _
  have hm : 3 ≤ mass w D := by
    calc
      _ = ∑ _j ∈ (nb p).image g, (1:ℝ) := by
        rw [sum_const,nsmul_eq_mul,card_image_of_injective _ b.inj,(centres p hp).1]; norm_num
      _ ≤ ∑ i ∈ (nb p).image g, mass w (D \ f i) := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
        exact ht j hj
      _ ≤ mass w D := by
        rw [incidences hs,mass]
        refine sum_le_sum fun v hv => mul_le_of_le_one_right (a.fam.pos v) ?_
        have h : ((nb p).image g ∩ omissions f Q v).card ≤ 1 := by
          obtain ⟨hv,hp'⟩ := mem_inter.mp (mem_sdiff.mp hv).1
          refine card_le_one.mpr ?_
          intro i hi k hk
          obtain ⟨hi,hi'⟩ := mem_inter.mp hi
          obtain ⟨hk,hk'⟩ := mem_inter.mp hk
          obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
          obtain ⟨l,hl,rfl⟩ := mem_image.mp hk
          exact congrArg g (b.no_two a (mem_filter.mp hv).2 hp
            (fun h => (mem_omissions.mp h).2 hp') hj hl hi' hk')
        exact_mod_cast h
  have h : mass w D + mass w U = mass w (living W f Q ∩ f (g p)) := sum_sdiff hu
  rw [active_left ho (b.mem p)] at h
  linarith only [h,hm]

end SevenModel

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
