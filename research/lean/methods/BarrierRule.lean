import BarrierActual

/-!
# A uniform rule restricted even to dense instances with a good avoidance estimate
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}

/-- The unit factor on the right is weaker than the one used to prove the survival bound. -/
def Rule (n k s : ℕ) (p t a q M : ℝ) : Prop :=
  ∀ (U : Finset ℕ) (H : Graph ℕ), n ≤ U.card → U.card ≤ 2*n →
    ranked H U k → Heavy q (q*U.card/4) H →
    coin U p (okay H) ≤ Real.exp (-(U.card*p)/4) →
    law U a (fun X => score H U t p X * charge H U X t p M q s) ≤
    (q/p) * law U a (fun X => score H U t p X * debt H U t p X)

theorem Scale.easy (g : Scale W D k s p t a z) (hz : 4 ≤ z) :
    coin (W ∪ D) p (okay (family W D k s)) ≤ Real.exp (-((W ∪ D).card*p)/4) := by
  apply (avoidance g hz).trans (Real.exp_le_exp.mpr _)
  rw [card_union_of_disjoint g.sep,Nat.cast_add]
  have hd : (D.card:ℝ) ≤ W.card := by exact_mod_cast g.aux
  linarith [mul_le_mul_of_nonneg_right hd g.hp.le]

theorem necessary (hs : s+2 ≤ k) (hp : 0 < p)
    (ht : 3*p/4 ≤ t) (ht' : t ≤ p) (hu : p ≤ 1)
    (hq : 0 < q) (ha : q ≤ a) (hs' : 4*a ≤ p) (hz : 4 ≤ z)
    (hn : a*n = z^2*k) (hw : 2*k ≤ q*n) (hm : 2*q*n ≤ M)
    (rule : Rule n k s p t a q M) :
    z^(k-1-s) ≤ (8192*(a/q))^k := by
  have h₀ := hq.trans_le ha
  have g := build hs hp ht ht' hu h₀ hs' hz hn
  have ht₁ : (range n ∪ extras n k s p z).card = n + (extras n k s p z).card := by
    rw [card_union_of_disjoint g.sep,card_range]
  have hd := g.aux
  rw [card_range] at hd
  have hq' : 2*k ≤ q*(range n).card := by rwa [card_range]
  have hm' : 2*q*(range n).card ≤ M := by rwa [card_range]
  have hh := rule _ _ (by rw [ht₁];omega) (by rw [ht₁];omega) (rank hs _ _)
    (g.heavy hq ha hq') (g.easy hz)
  by_contra! hc
  have hf := fails g (div_pos h₀ hq) hq ha (by field_simp;exact le_rfl)
    hm' zero_le_one (by rw [one_mul];exact hc)
  rw [one_mul] at hf
  exact hf.not_ge hh

end
end Flagship.Containers.Routing.RatioBound.Barrier
