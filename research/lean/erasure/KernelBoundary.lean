import KernelAbsent

/-!
# A first moment for blocked vertices after thinning
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

variable [DecidableEq V]

def boundary (W : Finset V) (K : Graph V) (X : Finset V) :=
  W.filter (fun i => insert i X ∉ K)

theorem boundary_cost (hk : IdealOn W K) (hf : Density W b g)
    (hi : Inside W (afterSet K X) g) :
    b * (boundary W K X).card ≤ ent W b g := by
  apply missing_cost hf (filter_subset _ _)
  intro Y hy hh
  have hm := (after_mem hk).mp (hi _ hy hh)
  refine disjoint_left.mpr fun i hv hi => ?_
  have hs : insert i X ⊆ X ∪ Y := insert_subset_iff.mpr
    ⟨mem_union_right _ hi,subset_union_left⟩
  exact (mem_filter.mp hv).2 (hk.lower hs hm)

theorem Split.boundary_le (hs : Split p a b) (ht : Trial W P p K f) :
    b * ex W a (Erasure.margin W b f) (fun X => ((boundary W K X).card : ℝ)) ≤
      2 * action W P p K f := by
  rw [←ex_scale]
  refine le_trans ((hs.margin ht.prob).le ?_) (hs.future_ent ht)
  intro X hx hm
  refine boundary_cost ht.ideal (hs.blue ht.prob hx hm) ?_
  intro Y hy hh
  exact (after_mem ht.ideal).mpr (ht.inside _ (union_subset hx hy) ((normal_pos hm).mp hh))

theorem Trial.boundary_le (ht : Trial W P p K f) (ha : 0 < a) (ha' : a ≤ P/4) :
    P * ex W a (red W p a f) (fun X => ((boundary W K X).card : ℝ)) ≤
      4 * action W P p K f := by
  have hp : a < p := by linarith [ht.times.lo,ht.times.pos]
  have hs := Split.rem ht.prob.small ha hp
  have hn := (hs.margin ht.prob).lower (x:=0)
    (h:=fun X => ((boundary W K X).card : ℝ)) (fun _ _ _ => by positivity)
  have hl : P ≤ 2 * remProb p a := by
    have hh := hs.total
    linarith [ht.times.lo,mul_pos ha hs.snd]
  unfold red
  linarith only [mul_le_mul_of_nonneg_right hl hn,hs.boundary_le ht]

end
end Flagship.Containers.Routing.Erasure
