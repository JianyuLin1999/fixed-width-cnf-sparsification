import SeventeenEightDiagonal

/-!
# Traces carrying an exterior label pair off on the square
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {i j : I} {k : ℕ}
variable {K D : Finset (Finset I)} {l p q r : I} {u₀ : V}

variable {A B : Finset I}

theorem FourTrace.forced (b : FourTrace W w f T J Q A l)
    (hp : p ∈ A) : ∃ i ∈ A, p ≠ i ∧ ∀ v ∈ (living W f A \ f l) \ f p, v ∉ f i := by
  by_contra! h
  obtain ⟨q,hq,i,hi,j,hj,hpi,hpj,hd⟩ := b.diagonals hp
  let X (r) := (f p ∩ f l) \ f r
  let Y := (living W f A \ f l) \ f q
  have he (r) (hr : r ∈ A) (hne : p ≠ r) : 1 ≤ mass w (X r) := by
    obtain ⟨v,hv,hr'⟩ := h r hr hne
    obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
    obtain ⟨hv,hl⟩ := mem_sdiff.mp hv
    have ht : through W f A (omissions f A v) l := ⟨v,hv,rfl,hl⟩
    refine (b.six.bad.fam.blocked ht (mem_sdiff.mpr
      ⟨hr,fun hh => (mem_omissions.mp hh).2 hr'⟩)).trans (b.six.bad.fam.mono ?_)
    intro u hu
    obtain ⟨hu,hu'⟩ := mem_sdiff.mp hu
    obtain ⟨hu,hu''⟩ := mem_inter.mp hu
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨core_in (mem_omissions.mpr ⟨hp,hv'⟩)
      (mem_sdiff.mp hu).1,hu''⟩,hu'⟩
  have hs (r) (hr : r ∈ A) : X r ⊆ f p \ core W f A := by
    intro v hv
    obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨(mem_inter.mp hv).1,fun hh => hv' (core_in hr hh)⟩
  have hh : Y ⊆ f p \ core W f A := by
    intro v hv
    obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
    have hr := (mem_filter.mp (mem_sdiff.mp hv).1).2
    exact mem_sdiff.mpr ⟨by_contra fun hh =>
      (hd _ hr).1 (mem_omissions.mpr ⟨hp,hh⟩) (mem_omissions.mpr ⟨hq,hv'⟩),
      fun h => hv' (core_in hq h)⟩
  have h₁ : Disjoint (X i) (X j) := by
    refine disjoint_left.mpr fun v hv hv' => ?_
    obtain ⟨hv,hv₀⟩ := mem_sdiff.mp hv
    have hi' : i ∈ omissions f A v := mem_omissions.mpr ⟨hi,hv₀⟩
    have hr : RowAt f A (omissions f A v) := ⟨⟨filter_subset _ _,fun h =>
      (mem_omissions.mp (h hp)).2 (mem_inter.mp hv).1⟩,⟨_,hi'⟩,v,rfl⟩
    exact (hd _ hr).2 hi' (mem_omissions.mpr ⟨hj,(mem_sdiff.mp hv').2⟩)
  have h₂ (r) : Disjoint (X r) Y := disjoint_left.mpr fun _ hv hv' =>
    (mem_sdiff.mp (mem_sdiff.mp hv').1).2 (mem_inter.mp (mem_sdiff.mp hv).1).2
  have hu := b.paid hp (union_subset (union_subset (hs i hi) (hs j hj)) hh)
  rw [mass,sum_union (disjoint_union_left.mpr ⟨h₂ i,h₂ j⟩),sum_union h₁] at hu
  change mass w (X i) + mass w (X j) + mass w Y ≤ _ at hu
  have hv : 2 - extra W w f J Q ≤ mass w Y := b.reach q hq
  linarith only [hu,hv,he i hi hpi,he j hj hpj,b.tight]

theorem FourTrace.uniform (b : FourTrace W w f T J Q A l)
    (hp : p ∈ A) : ∃ R, R.card = 2 ∧ ∀ S, through W f A S l → p ∈ S → S = R := by
  obtain ⟨i,hi,hne,h⟩ := b.forced hp
  have he : ({p,i} : Finset I).card = 2 := by simp [hne]
  refine ⟨{p,i},he,?_⟩
  rintro _ ⟨v,hv,rfl,hl⟩ hp'
  have hh := h v (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hv,hl⟩,(mem_omissions.mp hp').2⟩)
  exact (eq_of_subset_of_card_le (insert_subset hp'
    (singleton_subset_iff.mpr (mem_omissions.mpr ⟨hi,hh⟩)))
      ((b.small _ (mem_filter.mp hv).2).trans_eq he.symm)).symm

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
