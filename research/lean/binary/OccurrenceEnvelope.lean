import LiveFraction

/-!
# A two-level occurrence bound and the matching density in each leaf
-/
namespace Flagship.Binary.Paper
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


/-- All variables outside U have low degree, even counting both signs. -/
def Box (G : CNF n) (θ b z : ℝ) :=
    (G.card:ℝ) ≤ n*(θ*(1-θ)*b/2 + z) ∧
    ∃ U : Finset (Fin n), (U.card:ℝ) ≤ (1-θ)*n ∧
      (∀ i, (Containers.variableOcc G i:ℝ) ≤ θ*b + z) ∧
      ∀ i, i ∉ U → (Containers.variableOcc G i:ℝ) ≤ z

theorem mass_at (hn : 0 < n) (hh : ¬ Heavy F S x) (ha : Aligned F S D) (hx : 2 ≤ x)
    (y : Assignment n) :
    ((out F S y).card:ℝ) ≤ n*(fixed S*(1-fixed S)*(8*D)/2 + (x+2)) := by
  obtain ⟨l,hl⟩ := best F S hn
  have hc := degree_total hh hl
  have ht := mul_le_mul_of_nonneg_left (ha l)
    (Nat.cast_nonneg (α:=ℝ) (moving S).card)
  have hm : ((moving S).card:ℝ) ≤ n := by
    exact_mod_cast ((card_le_univ (moving S)).trans_eq (Fintype.card_fin n))
  have hu := mul_le_mul_of_nonneg_right hm (by linarith : 0 ≤ x)
  have hv : ((out F S y).card:ℝ) ≤ (pairs F S).card + (n:ℝ) := by exact_mod_cast out_card F S y
  rw [live_count S hn] at hc ht hu
  linarith only [hc,ht,hu,hv,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (by linarith : 0 ≤ x),
    Nat.cast_nonneg (α:=ℝ) n]

theorem live_box (hn : 0 < n) (hh : ¬ Heavy F S x) (ha : Aligned F S D) (hx : 2 ≤ x)
    (y : Assignment n) : Box (out F S y) (fixed S) (8*D) (x+2) := by
  refine ⟨mass_at hn hh ha hx y,moving S,(live_count S hn).le,?_,?_⟩
  · intro i
    change ((degree (out F S y) (i,true) + degree (out F S y) (i,false):ℕ):ℝ) ≤ _
    push_cast
    have hb (b : Bool) : (degree (out F S y) (i,b) : ℝ) ≤ degree (pairs F S) (i,b) + (1:ℝ) := by
      exact_mod_cast out_degree F S y (i,b)
    obtain ⟨b,hb'⟩ := light_side (by linarith : 0 < x) hh i
    have h₁ := ha (i,!b)
    cases b <;> simp only [Bool.not_true,Bool.not_false] at h₁ <;>
      linarith only [hb true,hb false,hb',h₁]
  intro i hi
  have h (b : Bool) : degree (out F S y) (i,b) ≤ 1 := by
    simpa [zero_off F S (l := (i,b)) hi] using out_degree F S y (i,b)
  have hv : Containers.variableOcc (out F S y) i ≤ 2 := Nat.add_le_add (h true) (h false)
  exact (show (Containers.variableOcc (out F S y) i:ℝ) ≤ 2 by exact_mod_cast hv).trans (by linarith)

end
end Flagship.Binary.Paper
