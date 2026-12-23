import DegreeAllowance

/-!
# Avoidance under a bound on the total number of long edges
-/
namespace Flagship.Containers.Routing.Degree
open Finset Function Fragments
open scoped Classical
noncomputable section
open Decision
variable {V : Type*} [DecidableEq V] {H G L : Graph V} {W B X S E T C A : Finset V}
variable {P : Finset V → Prop} {q a b δ K D : ℝ} {m : ℕ}

theorem lift_minimal (hc : Covers G (trim H)) : Covers G H := by
  constructor
  · intro E he
    obtain ⟨F,hf,hs⟩ := trim_cover H E he
    obtain ⟨I,hi,ht⟩ := hc.1 F hf
    exact ⟨I,hi,ht.trans hs⟩
  · intro E he
    obtain ⟨hn,F,hf,hs⟩ := hc.2 E he
    exact ⟨hn,F,trim_subset _ hf,hs⟩

theorem additive (hb : Based H W) (hm : 0 < m) (hq : 0 < q)
    (hu : q ≤ 1) (ha : 3*(m:ℝ)*q ≤ a) :
    ∃ G, Covers G H ∧ bill q G ≤ 3*q/a * loss (odds a) H W +
      q^m*q*(longEdges H m).card := by
  let A := smallAt (trim H) ∅ m
  have hp : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hs : A ⊆ H := (filter_subset _ _).trans (trim_subset H)
  have hr : ranked A W m := by
    intro E he
    exact ⟨(hb _ (hs he)).1,(hb _ (hs he)).2,by
      simpa only [sdiff_empty] using (mem_filter.mp he).2⟩
  have ht : ∀ E ∈ longEdges H m, m < E.card :=
    fun E he => lt_of_not_ge (by simpa only [sdiff_empty] using (mem_filter.mp he).2)
  obtain ⟨G,hg,he⟩ := short hr hm hq ha
  have hc := Shadow.covers_joint hg (own_cover (H:=longEdges H m)
    fun E h => card_pos.mp ((Nat.zero_le _).trans_lt (ht E h)))
  have heq : A ∪ longEdges H m = trim H := filter_union_filter_not_eq _ _
  rw [heq] at hc
  have h₁ : bill q (G ∪ longEdges H m) ≤ bill q G + bill q (longEdges H m) :=
    subadd (fun _ => hq.le) _ _
  refine ⟨_,lift_minimal hc,h₁.trans (add_le_add ?_ (large_cost hq.le hu ht))⟩
  have hn := he.trans (subset_loss hp.le hb hs)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hn
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith

end
end Flagship.Containers.Routing.Degree
