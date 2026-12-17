import ForcedCounts

/-!
# A path budget at the last costly split
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


/-- The past costly decisions each fixed at least the present maximum
degree, since the residual family decreases by inclusion. -/
def History (F : CNF n) (S : Set (Assignment n)) (t : ℕ) : Prop :=
  ∀ l, t * degree (pairs F S) l + (moving S).card ≤ n

def Stop (F : CNF n) (S : Set (Assignment n)) (D u : ℝ) : Prop :=
  ((pairs F S).card : ℝ) ≤ n * (D + u) ∧ ∀ l, (degree (pairs F S) l : ℝ) ≤ 8*D

def Heavy (F : CNF n) (S : Set (Assignment n)) (u : ℝ) : Prop :=
  ∃ i ∈ moving S, ∀ b, u ≤ degree (pairs F S) (i,b)

theorem History.weaken (ht : History F S t) (hu : U ⊆ S) : History F U t := by
  intro l
  exact le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ (degree_mono (pairs_mono F hu) _))
    (card_le_card (moving_mono hu))) (ht l)

theorem History.costly (ht : History F S t) (hs : Region F S) (hi : i ∈ moving S)
    (hmax : ∀ l, degree (pairs F S) l ≤ degree (pairs F S) (i,b₁)) :
    History F (splitAt S i (!b₁)) (t+1) := by
  intro l
  have hh := (degree_mono (pairs_mono F (split_subset S i (!b₁))) l).trans (hmax l)
  have ha := Nat.mul_le_mul_left t hh
  have hd := drop hs hi b₁
  have hp := ht (i,b₁)
  rw [Nat.add_mul,one_mul]
  omega

theorem number_limit (hD : 0 < D) (hpath : t*d + m ≤ n) (hn : 0 < n)
    (hth : 8*D ≤ d ∨ 2*n*D ≤ (m:ℝ)*d) : (t:ℝ) ≤ n/(8*D) := by
  have hh : (t:ℝ)*d + m ≤ n := by exact_mod_cast hpath
  apply (le_div_iff₀ (by positivity)).mpr
  rcases hth with ha | ha
  · nlinarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) t)]
  have hb := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) t)
  have hc := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) m)
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ) by positivity)
  nlinarith only [hb,hc,sq_nonneg ((n:ℝ)-2*m)]

theorem degree_total (hh : ¬Heavy F S x)
    {l : Fin n × Bool} (hl : ∀ a, degree (pairs F S) a ≤ degree (pairs F S) l) :
    2*((pairs F S).card:ℝ) ≤
      (moving S).card * ((degree (pairs F S) l:ℝ) + x) := by
  have eq := twice_pairs F S
  have h' : (∑ i ∈ moving S, ((degree (pairs F S) (i,true):ℝ) +
      degree (pairs F S) (i,false))) = 2 * (pairs F S).card := by exact_mod_cast eq
  rw [← h']
  conv_rhs => rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro i hi
  have hs : ¬ ∀ b, x ≤ degree (pairs F S) (i,b) := fun h => hh ⟨i,hi,h⟩
  push Not at hs
  obtain ⟨b,hb⟩ := hs
  have hc : ∀ b, (degree (pairs F S) (i,b):ℝ) ≤ degree (pairs F S) l :=
    fun b => by exact_mod_cast hl (i,b)
  cases b <;> linarith [hc true,hc false]

end
end Flagship.Binary
