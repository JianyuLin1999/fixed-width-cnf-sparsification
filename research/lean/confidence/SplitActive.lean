import SplitPool

/-!
# Weight lost when restricting labels to a row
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
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

def living (W : Finset V) (f : I → Finset V) (J : Finset I) :=
  W.filter fun v => RowAt f J (omissions f J v)

def bloc (W : Finset V) (f : I → Finset V) (J P : Finset I) :=
  W.filter fun v => omissions f J v = P

theorem living_sub (hp : P ⊆ J) : living W f P ⊆ living W f J := by
  intro v hv
  obtain ⟨hw,hv⟩ := mem_filter.mp hv
  obtain ⟨i,hi⟩ := hv.ne
  obtain ⟨hi,hm⟩ := mem_omissions.mp hi
  obtain ⟨j,hj,hk⟩ := hv.some_out
  refine mem_filter.mpr ⟨hw,⟨filter_subset _ _,?_⟩,
    ⟨i,mem_omissions.mpr ⟨hp hi,hm⟩⟩,v,rfl⟩
  exact fun he => hk (mem_omissions.mpr ⟨hj,(mem_omissions.mp (he (hp hj))).2⟩)

theorem RowAt.in_pool (hp : RowAt f J P) (hq : RowAt f J Q) (hd : Disjoint P Q) :
    bloc W f J Q ⊆ pool W f J P := by
  intro v hv
  obtain ⟨hw,he⟩ := mem_filter.mp hv
  obtain ⟨i,hi⟩ := hq.ne
  refine mem_sdiff.mpr ⟨mem_core.mpr ⟨hw,fun j hj => ?_⟩,fun hc => ?_⟩
  · by_contra hn
    exact disjoint_left.mp hd hj (he ▸ mem_omissions.mpr ⟨hp.sub.1 hj,hn⟩)
  rw [←he] at hi
  exact (mem_omissions.mp hi).2 (core_in (mem_omissions.mp hi).1 hc)

theorem Family.lost (h : Family W w f T) (hp : RowAt f J P) :
    mass w (living W f P) + extra W w f J P + mass w (bloc W f J P) ≤
      mass w (living W f J) := by
  have h₁ : Disjoint (living W f P) (pool W f J P) := by
    refine disjoint_left.mpr fun v hv hh => ?_
    obtain ⟨i,hi⟩ := (mem_filter.mp hv).2.ne
    exact (mem_omissions.mp hi).2 (core_in (mem_omissions.mp hi).1 (mem_sdiff.mp hh).1)
  have h₂ : Disjoint (living W f P ∪ pool W f J P) (bloc W f J P) := by
    refine disjoint_left.mpr fun v hv hh => ?_
    have he := (mem_filter.mp hh).2
    rcases mem_union.mp hv with ha|ha
    · obtain ⟨i,hi,hn⟩ := (mem_filter.mp ha).2.some_out
      exact hn (mem_omissions.mpr ⟨hi,(mem_omissions.mp (show i ∈ omissions f J v by
        rwa [he])).2⟩)
    obtain ⟨i,hi⟩ := hp.ne
    exact (mem_omissions.mp (show i ∈ omissions f J v by rwa [he])).2
      (core_in hi (mem_sdiff.mp ha).1)
  change mass w _ + mass w (pool W f J P) + mass w _ ≤ _
  unfold mass
  rw [←sum_union h₁,←sum_union h₂]
  apply h.mono
  refine union_subset (union_subset (living_sub hp.sub.1) ?_) ?_
  · exact fun v hv => mem_filter.mpr ⟨(mem_core.mp (mem_sdiff.mp hv).1).1,(hp.neighbor hv).1⟩
  intro v hv
  obtain ⟨hw,he⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hw,by rwa [he]⟩

theorem Family.living_drop (h : Family W w f T) (hp : RowAt f J P) :
    mass w (living W f P) ≤ mass w (living W f J) - extra W w f J P := by
  have hz : 0 ≤ mass w (bloc W f J P) := sum_nonneg fun v _ => h.pos v
  linarith [h.lost hp]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
