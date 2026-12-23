import PairTests

/-!
# An integral bipartite cover priced by one feasible transportation plan
-/
namespace Flagship.Containers.Routing.Pair
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H : Graph V} {L R A B W : Finset V}
variable {w : V → ℝ} {t T : ℝ}

theorem cap_nn (hw : ∀ i, 0 < w i) (H : Graph V) : 0 ≤ cap H w := by
  intro i j
  change 0 ≤ cap H w i j
  unfold cap
  split
  · exact (mul_pos (hw i) (hw j)).le
  · exact le_rfl

theorem packing (hc : Cross H L R) (hw : ∀ i, 0 < w i) :
    ∃ f, ∃ G : Graph V, Capacity.Feasible L R w w (cap H w) f ∧
      ((∀ E ∈ H, ∃ F ∈ G, F ⊆ E) ∧ ∀ F ∈ G, F.Nonempty) ∧
      price w G ≤ Capacity.value L R f := by
  obtain ⟨f,hf⟩ := Capacity.maximum (L:=L) (R:=R) (fun i _ => (hw i).le)
    (fun j _ => (hw j).le) (cap_nn hw H)
  obtain ⟨A,ha,B,_,he⟩ := Capacity.cut hf
  have hn : ∀ v, 0 ≤ w v := fun v => (hw v).le
  refine ⟨f,_,hf.1,cut_cover hc A B,?_⟩
  rw [he]
  apply (subadd hn _ _).trans
  apply add_le_add
  · exact (subadd hn _ _).trans (add_le_add (pin_cost hw _) (pin_cost hw _))
  · exact cross_cost hw (hc.1.mono ha sdiff_subset) _

end
end Flagship.Containers.Routing.Pair
