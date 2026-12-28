import JointTrace
import OmitFiber

/-!
# Residual price and the mass required for a collision
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {A W U X Y S F E D B Z : Finset V} {v₀ u₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

variable {H G : Graph V}
open Dyad Dyad.Exact Dyad.Exact.Edit

theorem active_left (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ P) :
    mass w (living W f P ∩ f i) = left W w f T P := by
  have hh : living W f P ∩ f i = f i \ core W f P := by
    ext v
    constructor
    · intro hv
      obtain ⟨hv,hh⟩ := mem_inter.mp hv
      exact mem_sdiff.mpr ⟨hh,(living_mem hv).2⟩
    intro hv
    obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
    have hh : ¬∀ k ∈ P, v ∈ f k := fun h => hn (mem_core.mpr ⟨(ho i).1 hv,h⟩)
    push Not at hh
    obtain ⟨k,hk,hv'⟩ := hh
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨(ho i).1 hv,⟨filter_subset _ _,
      fun ht => (mem_omissions.mp (ht hi)).2 hv⟩,⟨k,mem_omissions.mpr ⟨hk,hv'⟩⟩,v,rfl⟩,hv⟩
  rw [hh,left,mass,sum_sdiff_eq_sub (core_in hi),(ho i).2.1]
  rfl

theorem joint_omitted (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ P) :
    mass w (living W f P \ f i) + left W w f T P = mass w (living W f P) := by
  rw [←active_left ho hi]
  unfold mass
  rw [←sum_union (disjoint_sdiff_self_right.symm.mono_right inter_subset_right),
    sdiff_union_inter]

theorem Family.joint_mass (a : Family W w f T) (ho : ∀ i, Pure H W w T (f i))
    (hp : 1 < P.card) :
    1 + left W w f T P ≤ mass w (living W f P) := by
  obtain ⟨R,hr⟩ := a.exists_row hp
  obtain ⟨i,hi,hn⟩ := hr.some_out
  have he : 1 ≤ mass w (living W f P \ f i) := by
    refine (a.charge hr hi hn).trans (a.mono ?_)
    intro v hv
    obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
    obtain ⟨j,hj⟩ := hr.ne
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_core.mp hv).1,⟨filter_subset _ _,
      fun ht => (mem_omissions.mp (ht (hr.sub.1 hj))).2 (core_in hj hv)⟩,
      ⟨i,mem_omissions.mpr ⟨hi,hv'⟩⟩,v,rfl⟩,hv'⟩
  linarith only [he,joint_omitted ho hi]

theorem Family.joint_price (a : Family W w f T) (hp : 1 < P.card) :
    1 ≤ left W w f T P := by
  obtain ⟨R,hr⟩ := a.exists_row hp
  linarith only [a.remaining hr.ne, a.price_drop hr]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
