import VaryLinear

/-!
# The Gibbs form of the optimizing density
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

def restricted (K : Graph V) (l : Finset V → ℝ) (X : Finset V) :=
  if X ∈ K then exp (l X) else 0

theorem restricted_pos (hk : IdealOn W K) (hp : 0 < p) (hp' : p < 1) (l : Finset V → ℝ) :
    0 < avg W p (restricted K l) := by
  refine avg_positive_at hp hp' (fun X _ => ?_) (empty_subset _) ?_
  · unfold restricted
    split <;> [exact (exp_pos _).le; exact le_rfl]
  simp [restricted,hk.empty,exp_pos]

theorem restricted_iff : 0 < restricted K l X ↔ X ∈ K := by
  unfold restricted
  split <;> simp_all [exp_pos]

theorem restricted_trial (hk : IdealOn W K) (ht : Room P p) (l : Finset V → ℝ) :
    Trial W P p K (unitize W p (restricted K l)) := by
  have hm := restricted_pos hk ht.hp ht.lt l
  have hn : ∀ X ⊆ W, 0 ≤ restricted K l X := by
    intro X _
    unfold restricted
    split <;> [exact (exp_pos _).le;exact le_rfl]
  exact ⟨ht,hk,normal ht.hp ht.lt hn hm,fun _ _ hh =>
    restricted_iff.mp ((normal_pos hm).mp hh)⟩

theorem restricted_log (ht : Trial W P p K f) (l : Finset V → ℝ) :
    ex W p f (fun X => log (unitize W p (restricted K l) X)) =
      ex W p f l - log (avg W p (restricted K l)) := by
  rw [normal_log ht.prob (fun _ hx hm => restricted_iff.mpr (ht.inside _ hx hm))
    (restricted_pos ht.ideal ht.prob.pos ht.prob.small _)]
  exact congrArg (fun x => x - log (avg W p (restricted K l)))
    (ex_congr (fun X hx hm => by simp [restricted,ht.inside X hx hm]) ht.prob)

theorem Chosen.form (ht : Chosen W P p K f) (hx : X ⊆ W) :
    f X = unitize W p (restricted K (drift W p f)) X := by
  let l := drift W p f
  have hu := restricted_trial ht.ideal ht.times l
  have he := ht.linear Subset.rfl hu
  have hv := restricted_log hu l
  have hd := restricted_pos ht.ideal ht.prob.pos ht.prob.small l
  refine gibbs_eq ht.prob hu.prob
    (fun Y hy hm => (normal_pos hd).mpr (restricted_iff.mpr (ht.inside _ hy hm))) ?_ X hx
  rw [restricted_log ht.toTrial]
  change ent W p (unitize W p (restricted K l)) = _ at hv
  unfold l at *
  linarith

theorem Chosen.positive (ht : Chosen W P p K f) (hx : X ∈ K) : 0 < f X := by
  rw [ht.form (ht.ideal.ground hx),normal_pos
    (restricted_pos ht.ideal ht.prob.pos ht.prob.small _),restricted_iff]
  exact hx

end
end Flagship.Containers.Routing.Erasure
