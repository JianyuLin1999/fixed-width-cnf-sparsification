import ClockSection
import ClockMove

/-!
# Weighted charge for the boundary of a section
-/
namespace Flagship.Containers.Routing.Vertex
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {P p a b c d α β γ : V → ℝ}
variable {q t s x y z w u₀ ρ ℓ δ η : ℝ} {j k r m n : ℕ}
open Erasure (IdealOn Inside)

open Erasure (missing afterSet after_mem boundary)

theorem missing_avg (hs : S ⊆ W) (p : V → ℝ) :
    avg W p (missing S) = ∏ i ∈ S, (1-p i) := by
  classical
  induction S using Finset.induction_on generalizing W with
  | empty => simp [show missing (∅ : Finset V) = (fun _ => 1) by funext X; simp [missing]]
  | @insert i S hi ih =>
    obtain ⟨hw,hs⟩ := insert_subset_iff.mp hs
    have he : S ⊆ W.erase i :=
      fun x hx => mem_erase.mpr ⟨fun h => hi (h ▸ hx),hs hx⟩
    have hl : avg (W.erase i) p (missing (insert i S)) = avg (W.erase i) p (missing S) := by
      refine avg_congr (fun X hx => ?_) p
      have hn : i ∉ X := fun h => notMem_erase i W (hx h)
      simp [missing,disjoint_insert_left,hn]
    have hh : (fun X => missing (insert i S) (insert i X)) = fun _ => 0 := by
      funext X; simp [missing,disjoint_insert_left]
    conv_lhs => rw [←insert_erase hw,avg_insert (notMem_erase i W),hl,ih he,hh]
    rw [avg_const,prod_insert hi]
    ring

theorem missing_cost (hf : Density W p f) (hs : S ⊆ W)
    (hh : ∀ X ⊆ W, 0 < f X → Disjoint S X) :
    (∑ i ∈ S, p i) ≤ ent W p f := by
  have hp : ∀ i, 0 < 1-p i := fun i => sub_pos.mpr (hf.small i)
  have hu : 0 < avg W p (missing S) := by rw [missing_avg hs]; exact prod_pos fun i _ => hp i
  have h₁ : ∀ X ⊆ W, 0 < f X → missing S X = 1 :=
    fun X hx hm => if_pos (hh _ hx hm)
  have he := tilt_le hf (g:=missing S)
    (fun X hx hm => by rw [h₁ X hx hm]; norm_num)
    (fun _ _ => by unfold missing; split <;> norm_num) hu
  rw [missing_avg hs,log_prod (fun i _ => (hp i).ne'),
    ex_congr (h:=fun _ => 0) (fun X hx hm => by rw [h₁ X hx hm,log_one]) hf,
    hf.const] at he
  have hl : (∑ i ∈ S, log (1-p i)) ≤ -∑ i ∈ S, p i := by
    rw [←sum_neg_distrib]
    exact sum_le_sum fun i _ => (log_le_sub_one_of_pos (hp i)).trans_eq (by ring)
  linarith

variable [DecidableEq V]

theorem boundary_cost (hk : IdealOn W K) (hf : Density W b g)
    (hi : Inside W (afterSet K X) g) :
    (∑ i ∈ boundary W K X, b i) ≤ ent W b g := by
  apply missing_cost hf (filter_subset _ _)
  intro Y hy hh
  have hm := (after_mem hk).mp (hi _ hy hh)
  refine disjoint_left.mpr fun i hv hi => ?_
  have hs : insert i X ⊆ X ∪ Y := insert_subset_iff.mpr
    ⟨mem_union_right _ hi,subset_union_left⟩
  exact (mem_filter.mp hv).2 (hk.lower hs hm)

theorem Split.boundary_le (hs : Split p a b) (ht : Trial W P p K f) :
    ex W a (Vertex.margin W b f) (fun X => ∑ i ∈ boundary W K X, b i) ≤
      2 * action W P p K f := by
  refine le_trans ((hs.margin ht.prob).le ?_) (hs.future_ent ht)
  intro X hx hm
  refine boundary_cost ht.ideal (hs.blue ht.prob hx hm) ?_
  intro Y hy hh
  exact (after_mem ht.ideal).mpr (ht.inside _ (union_subset hx hy) ((normal_pos hm).mp hh))

theorem Trial.boundary_le (ht : Trial W P p K f) (ha : 0 ≺ a) (ha' : ∀ i, a i ≤ P i/4) :
    ex W a (red W p a f) (fun X => ∑ i ∈ boundary W K X, P i) ≤
      4 * action W P p K f := by
  have hp : a ≺ p := by
    intro i
    linarith [ht.times.lo i,show 0 < P i from ht.times.pos i,ha' i]
  have hs := Split.rem ht.prob.small ha hp
  have hl (i : V) : P i ≤ 2 * remProb p a i := by
    have hh := (hs.coord i).total
    have hv := mul_pos (hs.coord i).fst (hs.coord i).snd
    change P i ≤ 2 * Erasure.remProb (p i) (a i)
    change p i = a i + (1-a i)*Erasure.remProb (p i) (a i) at hh
    change 0 < a i*Erasure.remProb (p i) (a i) at hv
    linarith only [ht.times.lo i,ha' i,hh,hv]
  unfold red
  have he := (hs.margin ht.prob).le
    (g:=fun X => ∑ i ∈ boundary W K X, P i)
    (h:=fun X => 2*∑ i ∈ boundary W K X, remProb p a i)
    (fun X _ _ => by rw [mul_sum]; exact sum_le_sum fun i _ => hl i)
  rw [ex_scale] at he
  linarith only [he,hs.boundary_le ht]

end
end Flagship.Containers.Routing.Vertex
