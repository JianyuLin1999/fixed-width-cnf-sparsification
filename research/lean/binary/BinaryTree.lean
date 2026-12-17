import BinaryLeaves

/-!
# Simultaneous sharp leading coefficients via one signed decision tree
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


theorem tree {S : Set (Assignment n)} {t : ℕ} (hw : width 2 F) (hn : 0 < n) (hD : 0 < D) (hx : 2 ≤ x)
    (hs : Region F S) (ht : History F S t) (hb : (t:ℝ) ≤ n/(8*D)+1) :
    Attain S (D+x+1) (8*D+1) (envelope n D x (moving S).card t) := by
  by_cases hst : Stop F S D x
  · exact leaf hs hw hst (follows hb hx)
  by_cases hh : Heavy F S x
  · obtain ⟨i,hi,hh⟩ := hh
    have h : ∀ b, ((moving (splitAt S i b)).card:ℝ)+x ≤ (moving S).card := by
      intro b
      have hd := drop hs hi (!b)
      rw [Bool.not_not] at hd
      refine le_trans (add_le_add_right (hh (!b)) _) ?_
      exact_mod_cast hd
    exact Attain.join (tree hw hn hD hx (hs.branch hi true)
        (ht.weaken (split_subset _ _ _)) hb)
      (tree hw hn hD hx (hs.branch hi (!true)) (ht.weaken (split_subset _ _ _)) hb)
      (two_sided hx (h _) (h _))
  obtain ⟨i,hi,b,hm,hb'⟩ := pivot ht hn hD (by linarith) hst hh
  have hbp : ((t+1:ℕ):ℝ) ≤ n/(8*D)+1 := by push_cast; linarith only [hb']
  exact Attain.join (tree hw hn hD hx (hs.branch hi b)
      (ht.weaken (split_subset _ _ _)) hb)
    (tree hw hn hD hx (hs.branch hi (!b)) (ht.costly hs hi hm) hbp)
    (one_sided hx (shorter hi b) (shorter hi (!b)).le)
termination_by (moving S).card
decreasing_by all_goals exact shorter hi _

theorem partition (F : CNF n) (hw : width 2 F) (hn : 0 < n) (hD : 0 < D)
    (hx : 2 ≤ x) : Attain (sol F) (D+x+1) (8*D+1) (envelope n D x n 0) := by
  by_cases h : (sol F).Nonempty
  · have hroot : Region F (sol F) := ⟨h,Set.Subset.rfl,fun _ hx _ => hx⟩
    have hm : (moving (sol F)).card ≤ n :=
      (card_le_univ _).trans_eq (Fintype.card_fin _)
    have hh : History F (sol F) 0 := fun l => by simpa using hm
    obtain ⟨B,hB,hc⟩ := tree hw hn hD hx hroot hh (by simp; positivity)
    refine ⟨B,hB,hc.trans (Real.exp_le_exp.mpr ?_)⟩
    exact add_le_add_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm)
      (div_nonneg (by norm_num) (by linarith))) _
  · refine ⟨∅,?_,by simp [envelope, (Real.exp_pos _).le]⟩
    exact ⟨by simp,by simp,fun x hx => False.elim (h ⟨x,hx⟩),by simp⟩

end
end Flagship.Binary
