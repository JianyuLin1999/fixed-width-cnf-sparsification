import SplitRestrict
import EdgeEquality

/-!
# Doubling the list on a fresh unit block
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

theorem two_sides (hs : Disjoint S D) (ha : mass w S = 1) (hb : mass w D = 1) :
    ∃ g : Bool → Finset V, Injective g ∧
      ∀ i, Pure (singles S ⊻ singles D) (S ∪ D) w 1 (g i) := by
  have hn : S ≠ D := by
    rintro rfl
    have he : S = ∅ := by simpa using hs
    rw [he,mass,sum_empty] at ha
    norm_num at ha
  refine ⟨fun i => if i then S else D,?_,?_⟩
  · intro i j h
    cases i <;> cases j <;> simp_all only [Bool.false_eq_true,↓reduceIte,Ne.symm hn]
  intro i
  have ht (E) (he : E ∈ singles S ⊻ singles D) : ∃ v ∈ S, ∃ u ∈ D, E = {v,u} := by
    obtain ⟨A,hA,B,hB,rfl⟩ := mem_sups.mp he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hA
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hB
    exact ⟨v,hv,u,hu,by simp [sup_eq_union]⟩
  cases i
  · refine ⟨subset_union_right,hb,touches.mpr ?_⟩
    intro E he
    obtain ⟨v,_,u,hu,rfl⟩ := ht E he
    exact ⟨u,by simp,hu⟩
  refine ⟨subset_union_left,ha,touches.mpr ?_⟩
  intro E he
  obtain ⟨v,hv,_,_,rfl⟩ := ht E he
  exact ⟨v,by simp,hv⟩

theorem combine_injective {K : Type*} {g : K → Finset V}
    (hi : Injective f) (hj : Injective g) (ha : ∀ i, f i ⊆ S) (hb : ∀ j, g j ⊆ D)
    (hs : Disjoint S D) : Injective fun i : I × K => f i.1 ∪ g i.2 := by
  have he (i : I × K) : (f i.1 ∪ g i.2) ∩ S = f i.1 := by
    ext v
    have hh : v ∈ g i.2 → v ∉ S := fun hv h => disjoint_left.mp hs h (hb _ hv)
    have hv : v ∈ f i.1 → v ∈ S := fun h => ha _ h
    simp only [mem_union,mem_inter]
    tauto
  have hh (i : I × K) : (f i.1 ∪ g i.2) ∩ D = g i.2 := by
    ext v
    have hh : v ∈ f i.1 → v ∉ D := fun hv h => disjoint_left.mp hs (ha _ hv) h
    have hv : v ∈ g i.2 → v ∈ D := fun h => hb _ h
    simp only [mem_union,mem_inter]
    tauto
  intro i j h
  change f i.1 ∪ g i.2 = f j.1 ∪ g j.2 at h
  refine Prod.ext (hi ?_) (hj ?_)
  · rw [←he i,←he j,h]
  rw [←hh i,←hh j,h]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
