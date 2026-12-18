import OverlapWeights

/-!
# Summing the weighted faces over an arbitrary exact cover
-/
namespace Flagship.Binary.Multiplicity
open Finset Function Rate
open scoped Classical
noncomputable section
variable {b t s n h m i j k : ℕ} {L p q x y ρ : ℝ}
variable {F G : CNF (t*b)} {c : Clause (t*b)}
variable {u v : Fin t} {a d e : Fin b}
variable {z : Word t b} {w : Pattern t b} {A : Assignment (t*b)}
variable {P : Finset (Fin (t*b))} {J : Finset (Fin t)}
variable {C : Fin m → CNF (t*b)}

def load (C : Fin m → CNF n) (A : Assignment n) :=
  (univ.filter fun i => A ∈ sol (C i)).card

/-- No restriction on the number of pieces. -/
structure Scheme (C : Fin m → CNF (t*b)) (s : ℕ) : Prop where
  exact_cover : covered C = sol (blocks t b)
  narrow : ∀ j, width 2 (C j)
  budget : ∀ j, (C j).card+s ≤ t*b

def Bounded (C : Fin m → CNF n) (L : ℝ) :=
  ∀ A : Assignment n, (load C A : ℝ) ≤ L

theorem Scheme.sound (h : Scheme C s) (j : Fin m) : sol (C j) ⊆ sol (blocks t b) := by
  rw [← h.exact_cover]
  exact fun _ hx => ⟨_,hx⟩

theorem Scheme.credit (h : Scheme C s) (hx : 0 ≤ x) (hy : 0 ≤ y) (z : Word t b) :
    x^(t-s)*(x+y)^s ≤ ∑ j, ∑ w, transfer x y (C j) z w := by
  have hm : read (filled z) ∈ covered C := h.exact_cover.symm ▸ legal _
  obtain ⟨j,hj⟩ := hm
  obtain ⟨J,he,hf⟩ := face hj (h.sound j) (h.narrow j) (h.budget j)
  have h₁ := hf.value hx hy
  rw [he] at h₁
  exact h₁.trans (single_le_sum (f:=fun j => ∑ w, transfer x y (C j) z w)
    (fun _ _ => sum_nonneg fun _ _ => transfer_nn hx hy _ _ _) (mem_univ j))

def volume (x y : ℝ) (w : Pattern t b) := weight x y w * ∏ u, mult (w u)

theorem volume_nn (hx : 0 ≤ x) (hy : 0 ≤ y) (w : Pattern t b) :
    0 ≤ volume x y w := mul_nonneg (nonneg hx hy _) (prod_nonneg fun _ _ => mult_nn _)

theorem recovery (hx : 0 ≤ x) (hy : 0 ≤ y) (G : CNF (t*b)) (w : Pattern t b) :
    (∑ z, transfer x y G z w) ≤ (if read w ∈ sol G then 1 else 0) * volume x y w := by
  by_cases h : read w ∈ sol G
  · simp only [if_pos h,one_mul,volume]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (count_words G w) (nonneg hx hy w))
    rw [mul_sum]
    simp [transfer]
  have hn (z : Word t b) : ¬ Ticket G z w := fun he => h he.allowed
  simp [transfer,h,hn]

theorem Bounded.debit (h : Bounded C L) (hx : 0 ≤ x) (hy : 0 ≤ y) (w : Pattern t b) :
    ∑ j, ∑ z, transfer x y (C j) z w ≤ L * volume x y w := by
  refine (sum_le_sum (fun j _ => recovery hx hy (C j) w)).trans ?_
  rw [← sum_mul,sum_boole]
  exact mul_le_mul_of_nonneg_right (h _) (volume_nn hx hy w)

end
end Flagship.Binary.Multiplicity
