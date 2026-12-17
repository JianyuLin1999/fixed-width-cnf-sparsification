import Subsamples

/-!
# Exchanging the last sampled vertex with a deletion from a larger sample
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}


def Uniform (A : Finset (Point n)) (j : ℕ) := ∀ B ∈ A, B.card = j

def law (A : Finset (Point n)) (i : ℕ) (f : Point n → ℝ) :=
  avg A fun B => avg (B.powersetCard i) f

def tip (A : Finset (Point n)) (i : ℕ) (g : Point n → Fin n → ℝ) :=
  avg A fun B => avg B fun v => avg ((B.erase v).powersetCard i) fun X => g X v

def cut (g : Point n → Fin n → ℝ) (X : Point n) :=
  avg X fun v => g (X.erase v) v

theorem sum_deleted (B : Point n) (i : ℕ) (g : Point n → Fin n → ℝ) :
    ∑ X ∈ B.powersetCard (i+1), ∑ v ∈ X, g (X.erase v) v =
    ∑ v ∈ B, ∑ X ∈ (B.erase v).powersetCard i, g X v := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun z _ => ⟨z.2,z.1.erase z.2⟩) (fun z _ => ⟨insert z.1 z.2,z.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨X,v⟩ hz
    obtain ⟨hx,hv⟩ := mem_sigma.mp hz
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hx
    exact mem_sigma.mpr ⟨hs hv,mem_powersetCard.mpr ⟨erase_subset_erase _ hs,
      by simp only [card_erase_of_mem hv,hc,Nat.add_sub_cancel]⟩⟩
  · rintro ⟨v,X⟩ hz
    obtain ⟨hv,hx⟩ := mem_sigma.mp hz
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hx
    have hv' : v ∉ X := fun h => (mem_erase.mp (hs h)).1 rfl
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hv (hs.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem hv',hc]⟩,mem_insert_self _ _⟩
  · rintro ⟨X,v⟩ hz
    simp only [insert_erase (mem_sigma.mp hz).2]
  · rintro ⟨v,X⟩ hz
    have hv' : v ∉ X := fun h =>
      (mem_erase.mp ((mem_powersetCard.mp (mem_sigma.mp hz).2).1 h)).1 rfl
    simp only [erase_insert hv']
  · intros
    rfl

theorem avg_deleted (g : Point n → Fin n → ℝ) (_hi : i < X.card) :
    avg (X.powersetCard (i+1)) (cut g) =
    avg X fun v => avg ((X.erase v).powersetCard i) fun S => g S v := by
  have h (S) (hs : S ∈ X.powersetCard (i+1)) :
      cut g S = (∑ v ∈ S, g (S.erase v) v) / (↑(i+1:ℕ):ℝ) := by
    rw [cut,avg,(mem_powersetCard.mp hs).2]
  have k (v) (hv : v ∈ X) :
      avg ((X.erase v).powersetCard i) (fun S => g S v) =
      (∑ S ∈ (X.erase v).powersetCard i, g S v) / (X.card-1).choose i := by
    rw [avg,card_powersetCard,card_erase_of_mem hv]
  have hc : (↑(i+1:ℕ):ℝ)*X.card.choose (i+1) =
      ((X.card-1).choose i:ℝ)*X.card := by
    have he := Nat.choose_mul (n:=X.card) (k:=i+1) (s:=1) (by omega)
    simp only [Nat.choose_one_right,Nat.add_sub_cancel] at he
    rw [mul_comm,mul_comm _ (X.card:ℝ)]
    exact_mod_cast he
  rw [avg,avg,sum_congr rfl h,sum_congr rfl k,← sum_div,← sum_div,sum_deleted,
    div_div,div_div,card_powersetCard,hc]

theorem deleted (g : Point n → Fin n → ℝ) (ha : Uniform A j) (hi : i < j) :
    tip A i g = law A (i+1) (cut g) :=
  avg_congr fun B hb => (avg_deleted g (show i < B.card by rw [ha B hb]; exact hi)).symm

theorem smaller (g : Point n → Fin n → ℝ) (ha : Uniform A j) (hi : i < j) (hs : s ≤ i) :
    tip A i (fun X v => ∑ Z ∈ X.powersetCard s, g Z v) = i.choose s * tip A s g := by
  unfold tip
  rw [← avg_mul]
  refine avg_congr fun B hb => ?_
  rw [← avg_mul]
  exact avg_congr fun v hv => avg_nested (fun X => g X v) hs
    (by rw [card_erase_of_mem hv,ha B hb]; omega)

end
end Typical.Survival
