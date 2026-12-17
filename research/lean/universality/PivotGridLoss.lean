import PivotProportion

/-!
# Summing over the grid after a single coupling
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}


theorem fixed_set_loss (hp : 0 ≤ p) (hp' : p ≤ 1) (U : Finset (Fin n)) (d : ℕ) :
    coin (layer n d) p (fun R => mark (¬available (packed R) d U)) ≤
      coin (powersetCard d (univ \ U)) p (fun R => mark (¬Full d (univ \ U) R)) := by
  have hs : powersetCard d (univ \ U) ⊆ layer n d := fun _ he =>
    mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp he).2⟩
  have ha : Antitone (fun R => mark (¬Full d (univ \ U) R)) := by
    intro R R' h
    refine mark_order (mt ?_)
    rintro ⟨M,hm,hr,he⟩
    exact ⟨M,hm.trans h,hr,he⟩
  exact le_trans (coin_mono hp hp' (fun R _ => mark_order (mt full_available)))
    (coin_more hp hp' ha hs)

theorem grid_loss (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 0 ≤ x)
    (ht : ∀ s ∈ grid n d b a, ∀ U ∈ layer n s, coin (powersetCard d (univ \ U)) p
      (fun R => mark (¬Full d (univ \ U) R)) ≤ x) :
    coin (layer n d) p (fun R => mark (¬stocked (packed R) d b a)) ≤
      Universality.scale n * (4*(b:ℝ)+1) * (4*x) := by
  let f := fun s (R : Host n) => mark (¬abundant (packed R) d s)
  have h (R : Host n) (_ : R ⊆ layer n d) := mark_join (grid n d b a) (abundant (packed R) d)
  refine (coin_mono hp hp' h).trans ?_
  rw [coin_sum (grid n d b a) _ _ f]
  refine (sum_le_sum (g:=fun _ => 4*x) ?_).trans ?_
  swap
  · rw [sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (grid_count n d b a).trans
      (Nat.mul_le_mul_right _ (show n.log2+1 ≤ Universality.scale n by unfold Universality.scale;omega))
  intro s hs
  exact proportion_loss (grid_residue hs).1 hp hp'
    (fun U hu => (fixed_set_loss hp hp' _ _).trans (ht s hs U hu))

end
end Flagship.Containers.Routing.Universality.Pivot
