import SoftTouching

/-!
# Using the full length of the edges through a pair
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l h i j s z : ℕ}

theorem incident_sum (hb : Based H W) (hq : 0 < q) (hw : 0 < w) (S : Finset V) :
    kernel H q w S ≤ S.card*q +
      ∑ E ∈ neighborsOf H S, ∑ P ∈ E.powerset.erase ∅, w*(q^E.card/w^P.card) := by
  rw [kernel,mul_sum,Traces.split,sum_union (Traces.separate S)]
  refine add_le_add (first_cost hb hq.le hw S) ?_
  let f := fun (P E : Finset V) => if P ⊆ E then w*(q^E.card/w^P.card) else 0
  have hf (P E : Finset V) : 0 ≤ f P E := by unfold f; split <;> positivity
  have h (P : Finset V) (hp : P ∈ Traces.many S) :
      w*(fee q H P/w^P.card) ≤ ∑ E ∈ neighborsOf H S, f P E := by
    obtain ⟨hs,hp⟩ := belong.mp hp
    have hs' : through H P ⊆ neighborsOf H S := by
      intro E he
      obtain ⟨h₁,h₂⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨h₁,hp.trans (card_le_card (subset_inter hs h₂))⟩
    have ht := Traces.based hb P
    have hc := Half.lower ht q _ (own_cover fun _ he => (ht _ he).1)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs' (fun _ _ _ => hf _ _))
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc
      (pow_nonneg hw.le P.card)) hw.le).trans_eq ?_
    rw [bill_sum,sum_div,mul_sum]
    exact sum_congr rfl fun E he => (if_pos (mem_filter.mp he).2).symm
  refine (sum_le_sum h).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun E _ => ?_
  have hs : (Traces.many S).filter (fun P => P ⊆ E) ⊆ E.powerset.erase ∅ := by
    intro P hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    have := (belong.mp hp).2
    exact mem_erase.mpr ⟨(card_pos.mp (by omega : 0 < P.card)).ne_empty,mem_powerset.mpr h⟩
  simp only [f,←sum_filter]
  exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)

end
end Flagship.Containers.Routing.Soft.Families
