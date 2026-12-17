import EnergyControl

/-!
# Counts for the coupled input on a product of arbitrary local systems
-/
namespace Robust
open Finset
open scoped Classical
noncomputable section
variable {X Y L R : Type} {P : Side X L} {Q : Side Y R}
  {q m a : ℝ} {H : Matrix L R}

def leftLabels (P : Side X L) (p : X × Y) := P.label p.1
def rightLabels (Q : Side Y R) (p : X × Y) := Q.label p.2

def pairs (P : Side X L) (Q : Side Y R) (H : Matrix L R) :=
  survivors (P.base ×ˢ Q.base) (incid (leftLabels P) (rightLabels Q)) H

def countPairs (P : Side X L) (Q : Side Y R) (H : Matrix L R) := ((pairs P Q H).card:ℝ)

theorem count_nn (P : Side X L) (Q : Side Y R) (H : Matrix L R) :
    0 ≤ countPairs P Q H := Nat.cast_nonneg _

theorem safe_pairs (P : Side X L) (Q : Side Y R) (H : Matrix L R) :
    safe (incid (leftLabels P) (rightLabels Q)) H (pairs P Q H) :=
  fun _ he => (mem_filter.mp he).2

def leftEnergy (P : Side X L) (Q : Side Y R) (q m : ℝ) (H : Matrix L R) :=
  energy P Q (joinLabels P Q) q m H

def rightEnergy (P : Side X L) (Q : Side Y R) (q m : ℝ) (H : Matrix L R) :=
  energy Q P (fun y x => joinLabels P Q x y) q m H

def both (P : Side X L) (Q : Side Y R) (q m : ℝ) (H : Matrix L R) :=
  leftEnergy P Q q m H + rightEnergy P Q q m H

theorem both_nn (P : Side X L) (Q : Side Y R) (q m : ℝ) (H : Matrix L R) :
    0 ≤ both P Q q m H := add_nonneg (energy_nn _ _ _ _ _ _) (energy_nn _ _ _ _ _ _)

theorem count_control (hp : P.Regular q m a) (ha : 0 ≤ a)
    (Q : Side Y R) (H : Matrix L R) :
    countPairs P Q H ^ 2 ≤ a*leftEnergy P Q q m H := by
  change number (P.base ×ˢ Q.base) (fun p => joinLabels P Q p.1 p.2) H ^ 2 ≤ _
  rw [row_count]
  exact full_control hp ha (joinLabels P Q) H

variable [Fintype L] [Fintype R]

theorem count_mean (hp : P.Base m) (hq : Q.Base m) (h : 0 ≤ q) :
    target P Q q m ≤ ∑ H : Matrix L R, source q H * countPairs P Q H := by
  let f := fun p : X × Y => joinLabels P Q p.1 p.2
  have hs : P.full ×ˢ Q.full ⊆ P.base ×ˢ Q.base := product_subset_product hp.full hq.full
  refine le_trans (b:=∑ H : Matrix L R, source q H * number (P.full ×ˢ Q.full) f H) ?_
    (sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (number_mono hs f H) (source_nn h H))
  rw [first_sum]
  have ht (p : X × Y) (hp' : p ∈ P.full ×ˢ Q.full) :
      Real.exp (-q*(f p).card) = survival q m := by
    obtain ⟨hx,hy⟩ := mem_product.mp hp'
    unfold f joinLabels
    rw [card_product,Nat.cast_mul,hp.count _ hx,hq.count _ hy,survival,sq]
  rw [sum_congr rfl ht,sum_const,nsmul_eq_mul,card_product,Nat.cast_mul]
  exact le_rfl

theorem count_second (hp : P.Regular q m a) (hq : Q.Regular q m a) (h : 0 ≤ q) (ha : 0 ≤ a) :
    ∑ H : Matrix L R, source q H * countPairs P Q H ^ 2 ≤ a^4 * target P Q q m ^ 2 := by
  refine (sum_le_sum (fun H _ => mul_le_mul_of_nonneg_left (count_control hp ha Q H)
    (source_nn h H))).trans ?_
  simp only [mul_left_comm (source q _) a,← mul_sum]
  apply (mul_le_mul_of_nonneg_left (energy_mean hp hq (direct hp.toBase hq.toBase) h ha) ha).trans
  exact le_of_eq (by ring)

theorem both_mean (hp : P.Regular q m a) (hq : Q.Regular q m a) (h : 0 ≤ q) (ha : 0 ≤ a) :
    ∑ H : Matrix L R, source q H * both P Q q m H ≤ 2*a^3 * target P Q q m ^ 2 := by
  have h₁ := energy_mean hp hq (direct hp.toBase hq.toBase) h ha
  have h₂ := energy_mean hq hp (reverse hp.toBase hq.toBase) h ha
  rw [target_symm Q P] at h₂
  simp only [both,leftEnergy,rightEnergy,mul_add,sum_add_distrib]
  linarith only [h₁,h₂]

end
end Robust
