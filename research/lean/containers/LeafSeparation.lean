import LeafRateTail

/-!
# Failure of this transfer even when the avoidance estimate holds at twice the price
-/
namespace Flagship.Containers.Routing.Leaves
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {H A B : Graph V}
variable {h k m n r s : ℕ} {d b x z p q t : ℝ}


theorem separates (hb : 0 < b) (hd : 0 < d)
    (hl : width b d * ((k:ℝ)+1) ≤ s) (x : ℝ) (ht : 0 < t) :
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ 0 < (1:ℝ)/m ∧ (1:ℝ)/m < t ∧
      3*(1/(m:ℝ)) ≤ 1 ∧ x < (↑(n*(s+1) : ℕ) : ℝ) ∧
      ranked (garden s n m) univ (s+1) ∧
      (Heavy (1/m) (↑(n*(s+1) : ℕ)) (garden s n m) ∧
        ∃ G, Covers G (garden s n m) ∧ bill (1/m) G = ↑(n*(s+1) : ℕ)) ∧
      (∀ h : ℕ, 0 < h → (↑(n*(s+1) : ℕ) : ℝ) ≤ b*h →
        ¬ Certificate (d*(1/m)) (garden s n m) univ h k) ∧
      (∀ p : ℝ, 2*(1/m) ≤ p → p ≤ 1 →
        safeChance s n m p ≤ Real.exp (-(p/(4*(1/(m:ℝ)))) * (↑(n*(s+1) : ℕ)))) := by
  have hs : 0 < s := by
    have hw : 0 < width b d := by unfold width; positivity
    exact_mod_cast lt_of_lt_of_le (show (0:ℝ) < width b d * ((k:ℝ)+1) by positivity) hl
  obtain ⟨n,m,hn,hm,hq,ht',hx,hr,_,hc,_,hf,_⟩ := fails hb hd hl x
    (show 0 < min t (1/3) by positivity)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ht'
  exact ⟨n,m,hn,hm,hq,h₁,by linarith,hx,hr,hc,hf,fun _ => chance_quarter hs n hm⟩

end
end Flagship.Containers.Routing.Leaves
