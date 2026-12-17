import LeafBlocks
import SpanningMoment

/-!
# An averaging bound valid for every proposed witness
-/
namespace Flagship.Containers.Routing.Leaves
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {H A B : Graph V}
variable {h k m n r s : ℕ} {d b x z p q t : ℝ}

open Sprinkle Universality

/-- Each index has many copies. Sample the indices together in every block. -/
def core (s n m : ℕ) : Finset (Point s n m) :=
  (((univ : Finset (Slot s)).image Sum.inl) ×ˢ univ) ×ˢ univ

theorem size_core (s n m : ℕ) :
    (core s n m).card = 2*s*n*m := by
  simp [core,card_image_of_injective _ Sum.inl_injective,Slot]

def remove (X : Finset (Slot s)) : Part s → Prop
  | .inl v => v ∉ X
  | .inr S => S.card = s ∧ S ⊆ X

def left (s n m : ℕ) (X : Finset (Slot s)) : Finset (Point s n m) :=
  univ.filter fun v => ¬remove X v.1.1

theorem independent (s n m : ℕ) (X : Finset (Slot s)) :
    Legal (garden s n m) (left s n m X) := by
  intro E he hu
  obtain ⟨D,hd,a,rfl⟩ := in_blow.mp he
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hd
  obtain ⟨F,hf,rfl⟩ := mem_image.mp hi
  obtain ⟨S,hs,rfl⟩ := in_block.mp hf
  have hr (v) (hv : v ∈ row S) : ¬remove X v :=
    (mem_filter.mp (hu ((in_copy (z := ((v,i),a (v,i)))).mpr
      ⟨in_copy.mpr ⟨hv,rfl⟩,rfl⟩))).2
  have hb : S ⊆ X := fun v hv => not_not.mp
    (hr (Sum.inl v) (mem_insert_of_mem (mem_image_of_mem _ hv)))
  exact hr _ (mem_insert_self (Sum.inr S) _) ⟨hs,hb⟩

theorem point_loss (v : Point s n m) (hp : 0 ≤ p) :
    coin univ p (fun X => mark (remove X v.1.1)) ≤
      (if v ∈ core s n m then (1-p) else 0) + p^s := by
  rcases v with ⟨⟨i|T,j⟩,k⟩
  · have hf := coin_subset (subset_univ ({i} : Finset (Slot s))) p
    have hu := coin_plus univ p (fun X : Finset (Slot s) => mark (i ∉ X))
      (fun X : Finset (Slot s) => mark ({i} ⊆ X))
    have hh : (fun X : Finset (Slot s) => mark (i ∉ X) + mark ({i} ⊆ X)) =
        fun _ => (1:ℝ) := by
      funext X
      by_cases hi : i ∈ X <;> simp [hi,mark]
    rw [hh,coin_fixed,hf,card_singleton,pow_one] at hu
    simp [remove,core]
    linarith [pow_nonneg hp s]
  · by_cases hh : T.card = s
    · simpa [remove,hh,core] using (coin_subset (subset_univ T) p).le
    · simpa [remove,hh,core,coin_fixed] using pow_nonneg hp s

theorem mean_loss (hp : 0 ≤ p) (E : Finset (Point s n m)) :
    coin univ p (fun X => ((E \ left s n m X).card:ℝ)) ≤
      (E ∩ core s n m).card * (1-p) + E.card * p^s := by
  have hv (X : Finset (Slot s)) :
      ((E \ left s n m X).card:ℝ) = ∑ v ∈ E, mark (remove X v.1.1) := by
    rw [sum_mark]
    congr 2
    ext
    simp [left]
  simp_rw [hv]
  rw [coin_sum E _ _ (fun v X => mark (remove X v.1.1))]
  refine (sum_le_sum fun v (_ : v ∈ E) => point_loss v hp).trans ?_
  rw [sum_add_distrib,←sum_filter,filter_mem_eq_inter,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul]

theorem distance (hp : 0 ≤ p) (hu : p ≤ 1) (E : Finset (Point s n m))
    (hh : ∀ I, Legal (garden s n m) I → h ≤ (E \ I).card) :
    (h:ℝ) ≤ (E ∩ core s n m).card * (1-p) + E.card * p^s := by
  rw [←coin_fixed (univ : Finset (Slot s)) p (h:ℝ)]
  refine le_trans (coin_mono hp hu ?_) (mean_loss hp E)
  intro X _
  exact_mod_cast hh _ (independent s n m X)

end
end Flagship.Containers.Routing.Leaves
