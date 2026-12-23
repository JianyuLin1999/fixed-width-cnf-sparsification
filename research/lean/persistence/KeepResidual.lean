import KeepDefect
import BlockHitting

/-!
# Legal deletions are hitting sets on the part outside the core
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

def residual (H : Graph V) (Z : Finset V) :=
  (H.filter fun E => E ⊆ Z).image fun E => E \ core H Z

theorem residual_iff (hr : R ⊆ spare H Z) :
    Transversal.meets (residual H Z) R ↔ Legal H (Z \ R) := by
  constructor
  · intro h E he hs
    have ht : E \ core H Z ∈ residual H Z :=
      mem_image.mpr ⟨E,mem_filter.mpr ⟨he,hs.trans sdiff_subset⟩,rfl⟩
    obtain ⟨v,hv,hw⟩ := not_disjoint_iff.mp (h _ ht)
    exact (mem_sdiff.mp (hs (mem_sdiff.mp hv).1)).2 hw
  intro h E he hd
  obtain ⟨F,hf,rfl⟩ := mem_image.mp he
  obtain ⟨hf,hs⟩ := mem_filter.mp hf
  apply h _ hf
  exact fun _ hv => mem_sdiff.mpr ⟨hs hv,fun hw => disjoint_left.mp hd
    (mem_sdiff.mpr ⟨hv,(mem_sdiff.mp (hr hw)).2⟩) hw⟩

theorem miss_eq (H : Graph V) (p : V → ℝ) (Z : Finset V) :
    miss H p Z = Transversal.chance (residual H Z) (spare H Z) p := by
  rw [miss,failures,sum_filter,Transversal.chance,mean]
  refine sum_congr rfl fun R hr => ?_
  rw [residual_iff (mem_powerset.mp hr),mul_ite,mul_one,mul_zero]

def repairs (H : Graph V) (Z : Finset V) :=
  Transversal.terms (residual H Z) (spare H Z)

theorem repair_iff : R ∈ repairs H Z ↔ R ⊆ spare H Z ∧ Legal H (Z \ R) ∧
    ∀ S ⊆ R, Legal H (Z \ S) → S = R := by
  simp only [repairs,Transversal.terms,mem_filter,mem_powerset,Transversal.minimal]
  refine and_congr_right fun h => ?_
  rw [residual_iff h]
  exact and_congr_right fun _ => forall_congr' fun S =>
    forall_congr' fun (hs : S ⊆ R) => by rw [residual_iff (hs.trans h)]

end
end Flagship.Containers.Routing.Persistence
