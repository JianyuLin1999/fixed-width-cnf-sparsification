import LogRankQuestion

/-!
# Taking a minimum when some prices vanish
-/
namespace Flagship.Containers.Routing.WeightedCells
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {ι : Type v}
variable {H : Graph V} {S C T W I J U A B F X : Finset V} {v : V}
variable {w d β a b : V → ℝ} {t x y z : ℝ} {r : ℕ}

omit [DecidableEq V] in
theorem price_nn (hw : ∀ v, 0 ≤ w v) (G : Graph V) :
    0 ≤ Fragments.price w G :=
  sum_nonneg fun _ _ => prod_nonneg fun v _ => hw v

theorem cheapest (hb : Based H W) (hw : ∀ v, 0 ≤ w v) :
    ∃ G, Covers G H ∧ Precision.Costly H w (Fragments.price w G) := by
  let D := W.powerset.powerset.filter (fun G => Covers G H)
  have subset (G : Graph V) (hg : Covers G H) : G ∈ D :=
    mem_filter.mpr ⟨mem_powerset.mpr
      (fun F hf => mem_powerset.mpr (on_cover hb hg F hf).2),hg⟩
  have hd : D.Nonempty := ⟨H,subset H (own_cover (fun E he => (hb E he).1))⟩
  obtain ⟨G,hg,hmin⟩ := exists_min_image D (Fragments.price w) hd
  refine ⟨G,(mem_filter.mp hg).2,?_⟩
  intro U hu
  let A := U.filter fun F => ∃ E ∈ H, F ⊆ E
  have ha : Covers A H := by
    constructor
    · intro E he
      obtain ⟨F,hf,hfe⟩ := hu.1 E he
      exact ⟨F,mem_filter.mpr ⟨hf,E,he,hfe⟩,hfe⟩
    intro F hf
    exact ⟨hu.2 _ (mem_filter.mp hf).1,(mem_filter.mp hf).2⟩
  exact (hmin A (subset A ha)).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => prod_nonneg fun i _ => hw i))

end
end Flagship.Containers.Routing.WeightedCells
