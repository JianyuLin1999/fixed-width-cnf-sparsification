import SeventeenEightForced

/-!
# Exclusion of four-element traces on a six-row of maximum pool weight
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

theorem FourTrace.contradiction (b : FourTrace W w f T J Q A l) : False := by
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < A.card by rw [b.size];decide)
  obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr (show ((living W f A \ f l) \ f p) ≠ ∅ from by
    intro h
    have ht := b.reach p hp
    rw [h,mass,sum_empty] at ht
    exact b.pos.not_ge ht)
  obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
  obtain ⟨hv,hl⟩ := mem_sdiff.mp hv
  let R := omissions f A v
  have hr : RowAt f A R := (mem_filter.mp hv).2
  have ht : through W f A R l := ⟨v,hv,rfl,hl⟩
  have he : R.card = 2 := by
    obtain ⟨S,hs,h⟩ := b.uniform hp
    exact (congrArg Finset.card (h _ ht (mem_omissions.mpr ⟨hp,hv'⟩))).trans hs
  obtain ⟨j,hj,hj'⟩ := hr.some_out
  let Y := (living W f A \ f l) \ f j
  let X := (pool W f A R ∩ f l) \ f j
  have hs : Y ⊆ pool W f A R := by
    intro u hu
    obtain ⟨hu,hj₀⟩ := mem_sdiff.mp hu
    obtain ⟨hu,hl₀⟩ := mem_sdiff.mp hu
    refine mem_sdiff.mpr ⟨mem_core.mpr ⟨(mem_filter.mp hu).1,?_⟩,fun h => hj₀ (core_in hj h)⟩
    intro i hi
    by_contra hn
    obtain ⟨S,_,hS⟩ := b.uniform (hr.sub.1 hi)
    have h₁ := hS R ht hi
    have h₂ := hS _ ⟨u,hu,rfl,hl₀⟩ (mem_omissions.mpr ⟨hr.sub.1 hi,hn⟩)
    exact hj' ((h₂.trans h₁.symm) ▸ (show j ∈ omissions f A u from mem_omissions.mpr ⟨hj,hj₀⟩))
  have hd : Disjoint X Y := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp (mem_sdiff.mp h').1).2 (mem_inter.mp (mem_sdiff.mp h).1).2
  have hm := b.six.bad.fam.mono (show X ∪ Y ⊆ pool W f A R from
    union_subset (sdiff_subset.trans inter_subset_left) hs)
  rw [mass,sum_union hd] at hm
  change mass w X + mass w Y ≤ extra W w f A R at hm
  have h₁ : 1 ≤ mass w X := b.six.bad.fam.blocked ht (mem_sdiff.mpr ⟨hj,hj'⟩)
  have h₂ : 2 - extra W w f J Q ≤ mass w Y := b.reach j hj
  linarith only [hm,h₁,h₂,b.pair_cost hr he,b.tight]

theorem SixChoice.no_four (a : SixChoice W w f T J Q)
    (ho : ∀ i, Pure H W w T (f i)) (ha : RowAt f Q A) (he : A.card = 4) : False := by
  obtain ⟨l,h⟩ := a.four_trace ho ha he
  exact h.contradiction

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
