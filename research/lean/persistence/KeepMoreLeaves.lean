import KeepPrescribed

/-!
# Strict increase of the leaf factor on adjoining a positive coordinate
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

omit [DecidableEq V] in
theorem restrict_faces (hs : S ⊆ T) (j : ℕ) (q : V → ℝ) :
    faceMass (fun R => R ⊆ S) q T j = elementary q S j := by
  have he : faces (fun R => R ⊆ S) T j = S.powersetCard j := by
    ext R
    simp only [faces,mem_filter,mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hs,h.2⟩,h.1⟩⟩
  rw [faceMass,he,elementary]

omit [DecidableEq V] in
theorem restrict_tail (hs : S ⊆ T) (q : V → ℝ) :
    tail (fun R => R ⊆ S) q T = tail (fun _ => True) q S := by
  have he : S.powerset = T.powerset.filter (fun R => R ⊆ S) := by
    ext R
    simp only [mem_powerset,mem_filter]
    exact ⟨fun h => ⟨h.trans hs,h⟩,And.right⟩
  rw [tail,tail,he,sum_filter]
  refine sum_congr rfl fun R _ => ?_
  by_cases h : R ⊆ S <;> simp [h]

omit [DecidableEq V] in
theorem leaf_strict (hq : ∀ v, 0 < q v) (hs : S ⊂ T) (hn : 2 ≤ S.card) :
    leafFactor q S < leafFactor q T := by
  have hc : closedUnder (fun R => R ⊆ S) := fun _ _ h k => k.trans h
  have hp : 0 < faceMass (fun R => R ⊆ S) q T 2 := by
    rw [restrict_faces hs.1]
    exact elementary_pos hq hn
  have hh := proper_weights hc hq (hn.trans (card_le_card hs.1)) hp hs.2
  rw [restrict_tail hs.1,restrict_faces hs.1] at hh
  exact (div_lt_iff₀ (elementary_pos hq hn)).mpr hh

def addend (q : V → ℝ) (S : Finset V) :=
  ∑ R ∈ S.powerset, product q R * (if 1 ≤ R.card then 1 else 0)

theorem tail_insert (hv : v ∉ S) (q : V → ℝ) :
    tail (fun _ => True) q (insert v S) =
      tail (fun _ => True) q S + q v * addend q S := by
  rw [tail,sum_powerset_insert hv,tail,addend,mul_sum]
  refine congrArg (tail (fun _ => True) q S + ·) (sum_congr rfl fun R hr => ?_)
  have h : v ∉ R := fun hi => hv (mem_powerset.mp hr hi)
  simp only [product,prod_insert h,card_insert_of_notMem h,Nat.succ_le_succ_iff,and_true,mul_assoc]

end
end Flagship.Containers.Routing.Persistence
