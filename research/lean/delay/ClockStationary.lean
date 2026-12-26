import ClockSelection

/-!
# Stationarity and variations inside the support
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

section
def liftLog (g : Finset V → ℝ) (X : Finset V) :=
  2 * avg X eighth (fun Y => log (g Y))

variable [DecidableEq V]

def drift (W : Finset V) (p : V → ℝ) (f : Finset V → ℝ) :=
  liftLog (proj W p eighth f)

theorem log_projection (hf : Density W p f) (g : Finset V → ℝ) :
    ex W p f (liftLog g) =
      2*ex W (p*eighth) (proj W p eighth f) (fun X => log (g X)) := by
  rw [proj_ex hf e_lt,← ex_scale]
  rfl

theorem drift_exact (hf : Density W p f) :
    ex W p f (drift W p f) = 2 * ent W (p*eighth) (proj W p eighth f) :=
  log_projection hf _

theorem Chosen.carries (ht : Chosen W P p K f) (hs : G ⊆ K) (hu : Trial W P p G g) :
    Supports W (proj W p eighth f) (proj W p eighth g) :=
  fun _ hx hm => ht.full (hs (inside_proj hu.ideal hu.prob hu.inside e_lt _ hx hm))

theorem Chosen.linear (ht : Chosen W P p K f) (hs : G ⊆ K) (hu : Trial W P p G g) :
    ent W p f - ex W p f (drift W p f) + 2*log (mass W (P/16) K) ≤
      ent W p g - ex W p g (drift W p f) + 2*log (mass W (P/16) G) := by
  have hh := ht.least hs hu
  have hm := gibbs (hu.prob.proj e_pos e_lt) (ht.prob.proj e_pos e_lt) (ht.carries hs hu)
  unfold action at hh
  rw [drift_exact ht.prob,drift,log_projection hu.prob]
  linarith
end

section
variable [DecidableEq V]

def restricted (K : Graph V) (l : Finset V → ℝ) (X : Finset V) :=
  if X ∈ K then exp (l X) else 0

theorem restricted_pos (hk : IdealOn W K) (hp : 0 ≺ p) (hp' : p ≺ 1) (l : Finset V → ℝ) :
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

section
def cost (W : Finset V) (p : V → ℝ) (g f : Finset V → ℝ) :=
  ent W p g - ex W p g (fun X => log (f X))

theorem cost_nn (hg : Density W p g) (hf : Density W p f) (hs : Supports W f g) :
    0 ≤ cost W p g f := sub_nonneg.mpr (gibbs hg hf hs)

variable [DecidableEq V]

theorem Chosen.log_identity (ht : Chosen W P p K f) (hs : G ⊆ K) (hu : Trial W P p G g) :
    ex W p g (fun X => Real.log (f X)) =
      2 * ex W (p*eighth) (proj W p eighth g) (fun X => Real.log (proj W p eighth f X)) -
        Real.log (avg W p (restricted K (drift W p f))) := by
  have hu' : Trial W P p K g :=
    ⟨ht.times,ht.ideal,hu.prob,fun _ hx hm => hs (hu.inside _ hx hm)⟩
  rw [ex_congr (h:=fun X => Real.log (unitize W p (restricted K (drift W p f)) X))
    (fun X hx _ => congrArg Real.log (ht.form hx)) hu.prob,restricted_log hu',
    drift,log_projection hu.prob]

theorem Chosen.compare (ht : Chosen W P p K f) (hs : G ⊆ K) (hu : Trial W P p G g) :
    2*cost W (p*eighth) (proj W p eighth g) (proj W p eighth f) +
      2*Real.log (mass W (P/16) K) - 2*Real.log (mass W (P/16) G) ≤ cost W p g f := by
  have hh := ht.least hs hu
  have hl := ht.log_identity Subset.rfl ht.toTrial
  unfold action ent at hh
  unfold cost ent
  rw [ht.log_identity hs hu]
  linarith only [hh,hl]

theorem Chosen.contract_cost (ht : Chosen W P p K f) (hg : Density W p g)
    (hs : Supports W f g) :
    2*cost W (p*eighth) (proj W p eighth g) (proj W p eighth f) ≤ cost W p g f := by
  have hu : Trial W P p K g :=
    ⟨ht.times,ht.ideal,hg,fun _ hx hm => ht.inside _ hx (hs _ hx hm)⟩
  simpa only [add_sub_cancel_right] using ht.compare Subset.rfl hu
end

end
end Flagship.Containers.Routing.Vertex
