import ParityPartition
import OverlapRead

/-!
# Alternating and ordinary counts on products of positive cliques
-/
namespace Flagship.Binary.Parity
open Finset Function Rate
open scoped Classical
noncomputable section
variable {n s m : ℕ} {W X U : Finset (Fin n)} {i j k : Fin n}
variable {G H : CNF n} {c e : Clause n} {a d : Bool} {A B : Assignment n}
variable {S T : Finset (Assignment n)}
open Multiplicity
variable {b t : ℕ} {w w' : Pattern t b} {u : Fin t} {o : Option (Fin b)}
variable {C : Fin m → CNF (t*b)}

theorem inject : Injective (fun w : Pattern t b => Multiplicity.read w) := by
  intro w w' he
  change Multiplicity.read w = Multiplicity.read w' at he
  funext u
  have hf (i : Fin b) : w u = some i ↔ w' u = some i := by
    rw [← zero_pos w,← zero_pos w',he]
  cases hx : w u with
  | some v => exact ((hf v).mp hx).symm
  | none =>
    cases hy : w' u with
    | none => rfl
    | some i =>
      have := (hf i).mpr hy
      simp [hx] at this

theorem total (t b : ℕ) : (models (blocks t b)).card = (b+1)^t := by
  have hh : models (blocks t b) = univ.image Multiplicity.read := by
    ext A
    rw [model,mem_image]
    constructor
    · intro ha
      obtain ⟨w,rfl⟩ := encode ha
      exact ⟨w,mem_univ _,rfl⟩
    rintro ⟨w,_,rfl⟩
    exact legal w
  rw [hh,card_image_of_injective _ inject,card_univ]
  simp [Pattern]

def v (o : Option (Fin b)) : ℝ := if o = none then 1 else -1

theorem local_sign (w : Pattern t b) (u : Fin t) :
    ∏ a : Fin b, value (Multiplicity.read w (Multiplicity.pos u a)) = v (w u) := by
  cases he : w u with
  | none =>
    have ht (a : Fin b) := (read_pos (u:=u) (a:=a) w).mpr (by simp [he])
    simp [ht,value,v]
  | some i =>
    have hi := (zero_pos (u:=u) (a:=i) w).mpr he
    rw [← prod_erase_mul _ _ (mem_univ i)]
    have hh : ∏ a ∈ univ.erase i, value (Multiplicity.read w (Multiplicity.pos u a)) = 1 := by
      refine prod_eq_one ?_
      intro a ha
      have ht := (read_pos (u:=u) (a:=a) w).mpr (by simp [he,Ne.symm (mem_erase.mp ha).1])
      simp [ht,value]
    rw [hh,hi]
    simp [value,v]

theorem word_sign (w : Pattern t b) : charge (Multiplicity.read w) = ∏ u, v (w u) := by
  rw [charge,← Fintype.prod_equiv finProdFinEquiv
    (fun p : Fin t × Fin b => value (Multiplicity.read w (Multiplicity.pos p.1 p.2))) _
    (fun _ => rfl),Fintype.prod_prod_type]
  exact prod_congr rfl fun u _ => local_sign w u

theorem alternating (t b : ℕ) : subtotal (models (blocks t b)) = (1-(b:ℝ))^t := by
  have h : subtotal (models (blocks t b)) = ∑ w : Pattern t b, ∏ u, v (w u) := by
    symm
    refine sum_bij (fun w _ => Multiplicity.read w) (fun w _ => model.mpr (legal w))
      (fun _ _ _ _ he => inject he) ?_ (fun w _ => (word_sign w).symm)
    intro A ha
    obtain ⟨w,rfl⟩ := encode (model.mp ha)
    exact ⟨w,mem_univ _,rfl⟩
  rw [h,← Fintype.prod_sum (fun _ : Fin t => fun o : Option (Fin b) => v o)]
  simp [Fintype.sum_option,v,sub_eq_add_neg]

end
end Flagship.Binary.Parity
