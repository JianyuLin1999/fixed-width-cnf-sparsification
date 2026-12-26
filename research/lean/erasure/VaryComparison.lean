import VaryForm

/-!
# Comparison with arbitrary laws on a smaller ideal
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

def cost (W : Finset V) (p : ℝ) (g f : Finset V → ℝ) :=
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
end Flagship.Containers.Routing.Erasure
