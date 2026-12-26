import SplitComplete
import SplitRestrict

/-!
# Splitting off a complete component and passing to the smaller graph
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

open scoped FinsetFamily
open Dyad.Exact

theorem Half.peel (hp : Half W w f m P S D) (hq : Half W w f m Q D S)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) :
    H = (singles S ⊻ singles D) ∪ outside H (S ∪ D) := by
  ext E
  rw [mem_union]
  constructor
  · intro he
    by_cases hd : Disjoint E (S ∪ D)
    · exact Or.inr (mem_filter.mpr ⟨he,hd⟩)
    obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp hd
    left
    rcases mem_union.mp hv' with hs|hd'
    · obtain ⟨u,hu,_,rfl⟩ := hq.partner hr ho he hv hs
      exact complete_mem hs hu
    obtain ⟨u,hu,_,rfl⟩ := hp.partner hr ho he hv hd'
    rw [pair_comm]
    exact complete_mem hu hd'
  rintro (he|he)
  · obtain ⟨A,ha,B,hb,rfl⟩ := mem_sups.mp he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    simpa only [sup_eq_union,singleton_union] using hp.pair hq hw hr hc ho hv hu
  exact (mem_filter.mp he).1

theorem Half.priced (hp : Half W w f m P S D) (hw : ∀ v, 0 < w v)
    (hr : ranked H W 2) (hc : Costly H w (m+1)) (ho : ∀ i, Pure H W w (m+1) (f i)) :
    Costly (outside H (S ∪ D)) w m := by
  rw [hp.outside_eq hr ho]
  have h := outside_budget hw hc S
  have hh := hp.mass_one
  unfold mass at hh
  rwa [hh,add_sub_cancel_right] at h

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
