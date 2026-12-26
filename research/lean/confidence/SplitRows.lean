import SplitFamily

/-!
# Nonconstant rows and the increase in common weight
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

structure RowAt (f : I → Finset V) (J P : Finset I) : Prop where
  sub : P ⊂ J
  ne : P.Nonempty
  witness : ∃ v, omissions f J v = P

theorem RowAt.some_out (hp : RowAt f J P) : ∃ i ∈ J, i ∉ P := not_subset.mp hp.sub.2

theorem Family.exists_row (h : Family W w f T) (hh : 1 < J.card) :
    ∃ P, RowAt f J P := by
  have aux (i j : I) (hi : i ∈ J) (hj : j ∈ J) (hne : ¬ f i ⊆ f j) :
      ∃ P, RowAt f J P := by
    obtain ⟨v,hv,hw⟩ := not_subset.mp hne
    refine ⟨omissions f J v,⟨filter_subset _ _,?_⟩,⟨j,mem_omissions.mpr ⟨hj,hw⟩⟩,v,rfl⟩
    exact fun he => (mem_omissions.mp (he hi)).2 hv
  obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp hh
  by_cases hs : f i ⊆ f j
  · exact aux j i hj hi fun ht => hne (h.inj (Subset.antisymm hs ht))
  exact aux i j hi hj hs

def extra (W : Finset V) (w : V → ℝ) (f : I → Finset V) (J P : Finset I) :=
  mass w (core W f P \ core W f J)

theorem extra_add (hs : P ⊆ J) :
    extra W w f J P + mass w (core W f J) = mass w (core W f P) :=
  sum_sdiff (core_anti hs)

theorem Family.charge (h : Family W w f T) (hp : RowAt f J P)
    (hi : i ∈ J) (hi' : i ∉ P) : 1 ≤ mass w (core W f P \ f i) := by
  obtain ⟨v,he⟩ := hp.witness
  have hv : v ∈ f i := by
    by_contra hh
    exact hi' (he ▸ mem_omissions.mpr ⟨hi,hh⟩)
  rw [←he]
  exact h.unit J i hi v hv (by rw [he]; exact hp.ne)

theorem Family.gain (h : Family W w f T) (hp : RowAt f J P) :
    1 ≤ extra W w f J P := by
  obtain ⟨i,hi,hi'⟩ := hp.some_out
  exact (h.charge hp hi hi').trans (h.mono (sdiff_subset_sdiff Subset.rfl (core_in hi)))

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
