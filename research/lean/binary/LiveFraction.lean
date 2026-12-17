import PrintedModel

/-!
# Stop at a degree proportional to the fixed fraction of variables
-/
namespace Flagship.Binary.Paper
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


/-- x on the limiting curve is the fraction of variables no longer live. -/
def fixed (S : Set (Assignment n)) : ℝ := 1 - ((moving S).card:ℝ)/n

theorem live_count (S : Set (Assignment n)) (hn : 0 < n) :
    ((moving S).card:ℝ) = (1-fixed S)*n := by
  rw [fixed,sub_sub_cancel,div_mul_cancel₀ _ (by positivity)]

theorem fraction (S : Set (Assignment n)) (hn : 0 < n) : fixed S ∈ Set.Icc (0:ℝ) 1 := by
  have h : ((moving S).card:ℝ) ≤ n := by
    exact_mod_cast ((card_le_univ (moving S)).trans_eq (Fintype.card_fin n))
  exact ⟨sub_nonneg.mpr ((div_le_one (by positivity : (0:ℝ) < n)).mpr h),
    sub_le_self _ (by positivity)⟩

def Aligned (F : CNF n) (S : Set (Assignment n)) (D : ℝ) :=
    ∀ l, (degree (pairs F S) l:ℝ) ≤ 8*D*fixed S

theorem best (F : CNF n) (S : Set (Assignment n)) (hn : 0 < n) :
    ∃ l, ∀ u, degree (pairs F S) u ≤ degree (pairs F S) l := by
  obtain ⟨l,_,hh⟩ := exists_max_image univ (degree (pairs F S))
    (show (univ : Finset (Fin n × Bool)).Nonempty from ⟨(⟨0,hn⟩,true),mem_univ _⟩)
  exact ⟨l,fun u => hh u (mem_univ _)⟩

theorem next_split (ht : History F S t) (hn : 0 < n) (hD : 0 < D) (h : ¬ Aligned F S D) :
    ∃ i ∈ moving S, ∃ b, (∀ l, degree (pairs F S) l ≤ degree (pairs F S) (i,b)) ∧
      (t:ℝ) ≤ n/(8*D) := by
  obtain ⟨⟨i,b⟩,hm⟩ := best F S hn
  have hg : 8*D*fixed S < (degree (pairs F S) (i,b):ℝ) :=
    lt_of_not_ge (fun he => h (fun l => (Nat.cast_le.mpr (hm l)).trans he))
  have hf := (fraction S hn).1
  have hp : (0:ℝ) < degree (pairs F S) (i,b) := (by positivity : 0 ≤ 8*D*fixed S).trans_lt hg
  refine ⟨i,?_,b,hm,?_⟩
  · by_contra hi
    simp [zero_off F S (l := (i,b)) hi] at hp
  have hc : (t:ℝ) * degree (pairs F S) (i,b) + (moving S).card ≤ n := by
    exact_mod_cast ht (i,b)
  rw [live_count S hn] at hc
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ hp
  linarith only [mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ 8*D by positivity),
    mul_lt_mul_of_pos_left hg (by positivity : (0:ℝ) < n)]

end
end Flagship.Binary.Paper
