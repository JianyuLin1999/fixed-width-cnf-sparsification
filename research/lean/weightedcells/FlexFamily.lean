import FlexStep

/-!
# A single fingerprint for an arbitrary system of local price constraints
-/
namespace Flagship.Containers.Routing.WeightedCells
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {ι : Type v}
variable {H : Graph V} {S C T W I J U A B F X : Finset V} {v : V}
variable {w d β a b : V → ℝ} {t x y z : ℝ} {r : ℕ}

variable {L : ι → Graph V} {u d₀ : ι → V → ℝ} {n : ι → ℕ} {s : ι → ℝ}

theorem simultaneous (hr : ∀ i, ranked (L i) W (n i)) (hn : ∀ i, 1 ≤ n i)
    (hw : ∀ i v, 0 ≤ u i v) (hd : ∀ i v, d₀ i v < 1)
    (ht : ∀ i, Erasure.scale (n i) ≤ s i)
    (ha : ∀ v, 0 ≤ a v) (hc : ∀ i, Compatible (u i) (d₀ i) a b (s i)) :
    Partition (fun I => ∀ i, Legal (L i) I) (account a b)
      (fun T C => ∀ i, Local (L i) (u i) (d₀ i) (Erasure.coefficient (5/12) (n i) (s i)) T C)
      ∅ W := by
  have he : ∀ i, Legal (L i) ∅ := fun i E hE h =>
    (hr i E hE).1.ne_empty (subset_empty.mp h)
  refine iterate (fun _ _ hi hs i => (hi i).mono hs) he (empty_subset _) ?_
  intro S C hp hs _ hk
  obtain ⟨i,hi⟩ := not_forall.mp hk
  exact refine_one (fun _ hh => hh i) hs (hp i) (hw i) (hd i) (hn i)
    (fun E hm => (hr i E hm).2.2) (ht i) ha (hc i) hi

end
end Flagship.Containers.Routing.WeightedCells
