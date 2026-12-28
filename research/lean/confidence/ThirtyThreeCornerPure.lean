import SeventeenSpectrum

/-!
# Strictly internal traces and the cost of carrying exterior labels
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

theorem Family.corner_short (a : Family W w f T)
    (hn : mass w ((living W f J).filter fun v => omissions f J v ⊂ Q) < 1)
    (hq : RowAt f J Q) (hne : P ≠ R) :
    mass w (octShort W f J Q P) + mass w (octShort W f J Q R) < 1 := by
  have hd : Disjoint (octShort W f J Q P) (octShort W f J Q R) :=
    disjoint_left.mpr fun _ h h' =>
      hne ((mem_filter.mp h).2.1.symm.trans (mem_filter.mp h').2.1)
  have hs (A) : octShort W f J Q A ⊆ (living W f J).filter fun v => omissions f J v ⊂ Q := by
    intro v hv
    obtain ⟨hv,_,hs⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨living_sub hq.sub.1 hv,hs,fun h => ?_⟩
    have ht := (mem_filter.mp hv).2.sub.2
    rw [omissions_inside hq.sub.1] at ht
    exact ht (subset_inter Subset.rfl h)
  rw [mass,mass,←sum_union hd]
  exact lt_of_le_of_lt (a.mono (union_subset (hs P) (hs R))) hn

theorem Octet.corner_pure (b : Octet W w f T Q)
    (hz : left W w f T J < 5) (hq : RowAt f J Q) (he : P.card = 4)
    (hl : l ∈ J \ Q) (ht : through W f Q P l)
    (hv : u₀ ∈ living W f Q) (hu : omissions f Q u₀ = P) (hw : u₀ ∈ f l) :
    u₀ ∈ octShort W f J Q P := by
  refine mem_filter.mpr ⟨hv,hu,?_⟩
  by_contra hs
  obtain ⟨k,hk,hk'⟩ := not_subset.mp hs
  have hr := (mem_filter.mp (living_sub hq.sub.1 hv)).2
  have hp : RowAt f Q P := hu ▸ (mem_filter.mp hv).2
  obtain ⟨i,hi,hi'⟩ := hp.some_out
  have h₁ := b.fam.outside_charge hq (mem_sdiff.mpr ⟨hr.sub.1 hk,hk'⟩) hl hr hk
    (fun h => (mem_omissions.mp h).2 hw) ((omissions_inside hq.sub.1 u₀).symm.trans hu)
  have h₂ : 1 ≤ mass w (pool W f Q P ∩ f l) :=
    (b.fam.blocked ht (mem_sdiff.mpr ⟨hi,hi'⟩)).trans (b.fam.mono sdiff_subset)
  have h₃ : mass w (pool W f Q P \ f l) + mass w (pool W f Q P ∩ f l) = extra W w f Q P := by
    rw [mass,mass,←sum_union (disjoint_sdiff_self_right.symm.mono_right inter_subset_right),
      sdiff_union_inter]
    rfl
  linarith only [hz,h₁,h₂,h₃,b.three P hp.sub.1 (by omega),
    left_drop (W:=W) (T:=T) (w:=w) hq (le_refl _),
    left_drop (W:=W) (T:=T) (w:=w) hp (le_refl _)]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
