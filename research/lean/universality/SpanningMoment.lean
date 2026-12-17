import UniversalBlocks

/-!
# First moment of the clique count in a Bernoulli graph
-/
namespace Flagship.Containers.Routing.Universality
open Finset Function Fragments Sprinkle Filter
open scoped Classical Topology
noncomputable section
variable {n i j k l m Δ : ℕ} {p q x y z u a b d t δ ρ α ε ω : ℝ}

theorem coin_subset {V : Type*} [DecidableEq V] {S W : Finset V}
    (hs : S ⊆ W) (p : ℝ) :
    coin W p (fun Y => mark (S ⊆ Y)) = p^S.card := by
  induction S using Finset.induction_on generalizing W with
  | empty => simp [coin_fixed]
  | @insert v S hv ih =>
    obtain ⟨hw,hs⟩ := insert_subset_iff.mp hs
    have he : S ⊆ W.erase v :=
      fun x hx => mem_erase.mpr ⟨fun h => hv (h ▸ hx),hs hx⟩
    have hz : coin (W.erase v) p (fun Y => mark (insert v S ⊆ Y)) = 0 := by
      unfold coin
      refine sum_eq_zero fun Y hy => ?_
      dsimp only
      rw [mark_false (fun hh : insert v S ⊆ Y =>
        notMem_erase v W (mem_powerset.mp hy (insert_subset_iff.mp hh).1)),mul_zero]
    rw [←insert_erase hw,coin_insert (notMem_erase v W),hz]
    simp only [insert_subset_insert_iff hv,card_insert_of_notMem hv,pow_succ,ih he]
    ring

theorem moment (n k : ℕ) (p : ℝ) :
    coin (pairs n) p (fun G => ((cliques G k).card:ℝ)) =
      n.choose k * p^(k.choose 2) := by
  have he : (fun G : Host n => ((cliques G k).card:ℝ)) =
      fun G => ∑ S ∈ powersetCard k (univ : Finset (Fin n)), mark (powersetCard 2 S ⊆ G) := by
    funext G
    exact (sum_mark _ _).symm
  rw [he,coin_sum _ _ _ (fun S G => mark (powersetCard 2 S ⊆ G))]
  refine (sum_congr rfl (g := fun _ => p^(k.choose 2)) ?_).trans
    (by simp [card_powersetCard])
  intro S hs
  have hh : powersetCard 2 S ⊆ pairs n := fun E he =>
    mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp he).2⟩
  rw [coin_subset hh,card_powersetCard,(mem_powersetCard.mp hs).2]

def degreeSuccess (n Δ : ℕ) (p : ℝ) :=
  coin (pairs n) p (fun G => mark (AllDegree G Δ))

theorem clique_bound (hn : 2*(Δ+1) ≤ n) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    n * degreeSuccess n Δ p ≤
      (2*((Δ:ℝ)+1)) * ((n:ℝ)^(Δ+1)*p^((Δ+1).choose 2)) := by
  let A := fun G : Host n => mark (AllDegree G Δ)
  let B := fun G : Host n => ((cliques G (Δ+1)).card:ℝ)
  have h : ∀ G, n * A G ≤ (2*((Δ:ℝ)+1)) * B G := by
    intro G
    unfold A B
    by_cases hu : AllDegree G Δ
    · rw [mark_true hu,mul_one]
      have hh := needed hu
      have h₁ : n ≤ 2*(Δ+1) * (cliques G (Δ+1)).card := by
        rw [mul_assoc,mul_comm (Δ+1)];omega
      exact_mod_cast h₁
    rw [mark_false hu,mul_zero]; positivity
  have scale (c : ℝ) (f : Host n → ℝ) :
      coin (pairs n) p (fun G => c*f G) = c * coin (pairs n) p f := by
    simpa using coin_linear (pairs n) p c 0 f f
  have hh := coin_mono (W := pairs n) hp hp' (fun G _ => h G)
  rw [scale,scale] at hh
  unfold B at hh
  rw [moment] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (show (↑(n.choose (Δ+1)):ℝ) ≤ (n:ℝ)^(Δ+1) by exact_mod_cast Nat.choose_le_pow _ _)
    (by positivity)) (by positivity))

end
end Flagship.Containers.Routing.Universality
