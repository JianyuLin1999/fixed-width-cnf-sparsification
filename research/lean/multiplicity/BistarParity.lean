import BistarBalanced

/-!
# The classes have known sizes and contain all input assignments
-/
namespace Flagship.Binary.Stars.Balance
open Finset Function Rate Multiplicity Parity
open scoped Classical
noncomputable section
variable {b t L : ℕ} {w w' : Pattern t b} {o : Option (Fin b)} {a : Fin b}
variable {S T : Finset (Assignment (t*b))} {r : ℝ}
local notation "rd" => Multiplicity.read
local notation "atp" => Multiplicity.pos
variable {n : ℕ}

def part (S : Finset (Assignment n)) (r : ℝ) := S.filter fun A => charge A = r

theorem colour (A : Assignment n) : charge A = 1 ∨ charge A = -1 := by
  have ht := magnitude A
  rcases le_total 0 (charge A) with he|he
  · exact Or.inl ((abs_of_nonneg he).symm.trans ht)
  rw [abs_of_nonpos he] at ht
  right
  linarith

theorem add_parts (S : Finset (Assignment n)) :
    S.card = (part S 1).card + (part S (-1)).card := by
  have he : S.filter (fun A => ¬charge A = 1) = part S (-1) := by
    ext A
    simp only [part,mem_filter]
    rcases colour A with h|h <;> norm_num [h]
  unfold part
  rw [←show S.filter (fun A => ¬charge A = 1) = S.filter (fun A => charge A = -1) from he]
  exact (card_filter_add_card_filter_not ..).symm

theorem signed_parts (S : Finset (Assignment n)) :
    subtotal S = ((part S 1).card:ℝ) - (part S (-1)).card := by
  have he (A : Assignment n) : charge A =
      (if charge A = 1 then (1:ℝ) else 0) - (if charge A = -1 then 1 else 0) := by
    rcases colour A with h|h <;> norm_num [h]
  calc
    _ = ∑ A ∈ S, ((if charge A = 1 then (1:ℝ) else 0) -
        (if charge A = -1 then 1 else 0)) := sum_congr rfl fun A _ => he A
    _ = _ := by simp [sum_sub_distrib,part]

def indicator (S : Finset (Assignment (t*b))) (w : Pattern t b) : ℝ :=
  if rd w ∈ S then 1 else 0

theorem side_eq (h : S ⊆ models (blocks t b)) (r : ℝ) :
    side r (indicator S) = (part S r).card := by
  have hh : (univ.filter fun w : Pattern t b => tone w = r ∧ rd w ∈ S).image rd =
      part S r := by
    ext A
    rw [part,mem_filter,mem_image]
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨hc,ha⟩ := (mem_filter.mp hw).2
      exact ⟨ha,hc⟩
    rintro ⟨ha,hc⟩
    obtain ⟨w,rfl⟩ := encode (model.mp (h ha))
    exact ⟨w,mem_filter.mpr ⟨mem_univ _,hc,ha⟩,rfl⟩
  rw [←hh,card_image_of_injective _ Parity.inject,←sum_boole]
  unfold side indicator
  apply sum_congr rfl
  intro w _
  split_ifs <;> grind

theorem mass_eq (t b : ℕ) (r : ℝ) :
    mass t b r = (part (models (blocks t b)) r).card := by
  rw [←side_eq (Subset.rfl)]
  have he : indicator (models (blocks t b)) = fun _ : Pattern t b => 1 := by
    ext w
    simp [indicator,legal]
  rw [he]
  rfl

theorem add (t b : ℕ) : mass t b 1 + mass t b (-1) = ((b:ℝ)+1)^t := by
  rw [mass_eq,mass_eq,←Nat.cast_add,←add_parts,total]
  push_cast
  rfl

theorem sub (t b : ℕ) : mass t b 1 - mass t b (-1) = (1-(b:ℝ))^t := by
  rw [mass_eq,mass_eq,←signed_parts,alternating]

end
end Flagship.Binary.Stars.Balance
