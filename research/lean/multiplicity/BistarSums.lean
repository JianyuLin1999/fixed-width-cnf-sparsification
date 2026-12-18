import BistarPattern

/-!
# Parity-restricted sums and the addition of a block
-/
namespace Flagship.Binary.Stars.Balance
open Finset Function Rate Multiplicity Parity
open scoped Classical
noncomputable section
variable {b t L : ℕ} {w w' : Pattern t b} {o : Option (Fin b)} {a : Fin b}
variable {S T : Finset (Assignment (t*b))} {r : ℝ}
local notation "rd" => Multiplicity.read
local notation "atp" => Multiplicity.pos

def side (r : ℝ) (f : Pattern t b → ℝ) := ∑ w, if tone w = r then f w else 0

def mass (t b : ℕ) (r : ℝ) := side r (fun _ : Pattern t b => 1)

theorem mass_nonneg (t b : ℕ) (r : ℝ) : 0 ≤ mass t b r := by
  unfold mass side
  exact sum_nonneg fun _ _ => by split <;> simp

theorem side_le {f g : Pattern t b → ℝ} (h : ∀ w, f w ≤ g w) : side r f ≤ side r g := by
  unfold side
  apply sum_le_sum
  intro w _
  split
  · exact h w
  exact le_rfl

def slice (f : Pattern (t+1) b → ℝ) (o : Option (Fin b)) (w : Pattern t b) := f (put o w)

theorem add_side (f : Pattern (t+1) b → ℝ) (r : ℝ) :
    side r f = side r (slice f none) + ∑ a, side (-r) (slice f (some a)) := by
  let F := fun x : Option (Fin b) × Pattern t b =>
    if tone (put x.1 x.2) = r then f (put x.1 x.2) else 0
  have he : side r f = ∑ x, F x := by
    symm
    exact Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (t+1) => Option (Fin b))) _ _
      (fun _ => rfl)
  rw [he,Fintype.sum_prod_type,Fintype.sum_option]
  simp only [F,put_none,put_leaf,side,slice,neg_eq_iff_eq_neg]

theorem add_mass (t b : ℕ) (r : ℝ) :
    mass (t+1) b r = mass t b r + b*mass t b (-r) := by
  unfold mass
  rw [add_side]
  change _ + (∑ _ : Fin b, mass t b (-r)) = _
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; rfl

theorem transfer {u v b F H G K : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 ≤ b)
    (h₁ : v*F ≤ u*G) (h₂ : u*H ≤ v*K) (h₃ : b*F ≤ K) (h₄ : H ≤ b*G) :
    (v+b*u)*(F+H) ≤ (u+b*v)*(G+K) := by
  rcases le_total v u with h|h
  · by_cases he : u = 0
    · have hv' : v = 0 := by linarith
      simp [he,hv']
    apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hu (Ne.symm he))
    have hh := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ u+b*v by positivity)
    have hi := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ v+b*u by positivity)
    have hj := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ u^2-v^2 by nlinarith)
    linarith only [hh,hi,hj]
  by_cases he : v = 0
  · have hu' : u = 0 := by linarith
    simp [he,hu']
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hv (Ne.symm he))
  have hh := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ v+b*u by positivity)
  have hi := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ u+b*v by positivity)
  have hj := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ v^2-u^2 by nlinarith)
  linarith only [hh,hi,hj]

end
end Flagship.Binary.Stars.Balance
