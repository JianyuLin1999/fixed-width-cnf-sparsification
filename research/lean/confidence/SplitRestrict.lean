import SplitHalves

/-!
# Removing a unit side and preserving all covers on its half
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

def Many (H : Graph V) (W : Finset V) (w : V → ℝ) (m : ℕ) : Prop :=
  ∃ g : Fin (2^m) → Finset V, Injective g ∧ ∀ i, Pure H W w m (g i)

theorem Half.trim (hp : Half W w f m P S D) (hi : i ∈ P)
    (ho : Pure H W w (m+1) (f i)) :
    Pure (outside H (S ∪ D)) (W \ (S ∪ D)) w m (f i \ S) := by
  refine ⟨?_,?_,touches.mpr ?_⟩
  · intro v hv
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨ho.1 ha,fun hv => (mem_union.mp hv).elim hb
      (fun hh => disjoint_left.mp (hp.skip i hi) hh ha)⟩
  · have he := sum_sdiff (f:=w) (hp.inside hi)
    have hh := hp.mass_one
    unfold mass at hh
    rw [hh,ho.2.1] at he
    linarith
  intro E he
  obtain ⟨he,hd⟩ := mem_filter.mp he
  obtain ⟨v,hv,hv'⟩ := touches.mp ho.2.2 E he
  exact ⟨v,hv,mem_sdiff.mpr ⟨hv',fun h => disjoint_left.mp hd hv (mem_union_left _ h)⟩⟩

theorem Half.restrict (hp : Half W w f m P S D) (hi : Injective f)
    (ho : ∀ i, Pure H W w (m+1) (f i)) :
    Many (outside H (S ∪ D)) (W \ (S ∪ D)) w m := by
  let e := (equivFinOfCardEq hp.size).symm
  refine ⟨fun i => f (e i).val \ S,?_,fun i => hp.trim (e i).property (ho _)⟩
  intro i j he
  have hh := congrArg (fun A => A ∪ S) he
  change (f (e i).val \ S) ∪ S = (f (e j).val \ S) ∪ S at hh
  rw [sdiff_union_of_subset (hp.inside (e i).property),
    sdiff_union_of_subset (hp.inside (e j).property)] at hh
  exact e.injective (Subtype.ext (hi hh))

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
