import FlexCap
import FlexFamily

/-!
# One logarithmic fingerprint for any number of weighted hypergraphs
-/
namespace Flagship.Containers.Routing.WeightedCells
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {ι : Type v}
variable {H : Graph V} {S C T W I J U A B F X : Finset V} {v : V}
variable {w d β a b : V → ℝ} {t x y z : ℝ} {r : ℕ}

variable {L : ι → Graph V} {u : ι → V → ℝ} {n : ι → ℕ} {δ : ι → ℝ}

theorem cover_everywhere (hr : ∀ i, ranked (L i) W (n i)) (hn : ∀ i, 1 ≤ n i)
    (hw : ∀ i v, 0 ≤ u i v) (hd : ∀ i, 0 < δ i) (hu : ∀ i, δ i < 3)
    (hb : ∀ i v, (3-δ i)*(Erasure.scale (n i)*u i v) ≤ δ i*b v) :
    ∃ f g : Finset V → Finset V, ∀ I, I ⊆ W → (∀ i, Legal (L i) I) →
      f I ⊆ I ∧ I ⊆ g (f I) ∧ g (f I) ⊆ W ∧
      (∀ J, (∀ i, Legal (L i) J) → f I ⊆ J → J ⊆ g (f I) → f J = f I) ∧
      ((f I).card : ℝ) ≤ (∑ v ∈ W \ g (f I), b v) ∧
      ∀ i, ∀ A ⊆ g (f I), ∃ G, Covers G (induced (L i) A) ∧ Based G (A \ f I) ∧
        Fragments.price (u i) G ≤ δ i*∑ v ∈ A \ f I, u i v := by
  obtain ⟨f,g,h⟩ := simultaneous (d₀:=fun i _ => δ i/3) (s:=fun i => Erasure.scale (n i))
    hr hn hw (fun i _ => by linarith [hu i]) (fun _ => le_rfl)
    (fun _ => one_pos.le) (fun i =>
      compatible_one (Erasure.scale_pos (n i)) (hw i) (hd i) (hu i) (hb i))
  refine ⟨f,g,fun I hI hi => ?_⟩
  obtain ⟨_,hc,hg,hW,hj,hk,hl⟩ := h I hi (empty_subset _) hI
  refine ⟨hc,hg,hW,hj,bounded_card hW hk,?_⟩
  intro i A hA
  obtain ⟨G,hG,hB,hc'⟩ := hl i A hA
  refine ⟨G,hG,hB,?_⟩
  have hm : 1/3 ≤ Erasure.coefficient (5/12) (n i) (Erasure.scale (n i)) := le_max_left _ _
  rw [load,←mul_sum] at hc'
  linarith only [hc',mul_le_mul_of_nonneg_right hm (price_nn (hw i) G)]

end
end Flagship.Containers.Routing.WeightedCells
