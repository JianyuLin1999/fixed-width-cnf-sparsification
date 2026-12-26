import SplitRows

/-!
# Rows disjoint from a fixed row
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}

def pool (W : Finset V) (f : I → Finset V) (J P : Finset I) :=
  core W f P \ core W f J

theorem pool_charge (hi : i ∈ J) :
    pool W f J P \ f i = core W f P \ f i := by
  refine Subset.antisymm (sdiff_subset_sdiff sdiff_subset Subset.rfl) ?_
  intro v hv
  obtain ⟨h,hh⟩ := mem_sdiff.mp hv
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h,fun hu => hh (core_in hi hu)⟩,hh⟩

theorem RowAt.neighbor (hp : RowAt f J P) (hv : v₀ ∈ pool W f J P) :
    RowAt f J (omissions f J v₀) ∧ Disjoint P (omissions f J v₀) := by
  obtain ⟨hc,hn⟩ := mem_sdiff.mp hv
  obtain ⟨hw,hh⟩ := mem_core.mp hc
  have he : ¬ ∀ i ∈ J, v₀ ∈ f i := fun h => hn (mem_core.mpr ⟨hw,h⟩)
  push Not at he
  obtain ⟨i,hi,hvi⟩ := he
  obtain ⟨j,hj⟩ := hp.ne
  exact ⟨⟨⟨filter_subset _ _,fun hs => (mem_omissions.mp (hs (hp.sub.1 hj))).2 (hh j hj)⟩,
    ⟨i,mem_omissions.mpr ⟨hi,hvi⟩⟩,v₀,rfl⟩,
    disjoint_left.mpr fun k hk h => (mem_omissions.mp h).2 (hh k hk)⟩

def left (W : Finset V) (w : V → ℝ) (f : I → Finset V) (T : ℝ) (J : Finset I) :=
  T - mass w (core W f J)

theorem Family.remaining (h : Family W w f T) (hj : J.Nonempty) :
    0 ≤ left W w f T J := sub_nonneg.mpr (h.price hj)

theorem left_drop (hq : RowAt f J Q) (hx : x ≤ extra W w f J Q) :
    left W w f T Q ≤ left W w f T J - x := by
  unfold left
  linarith [extra_add (w:=w) (W:=W) (f:=f) hq.sub.1]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
