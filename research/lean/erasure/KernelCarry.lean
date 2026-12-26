import KernelConditional

/-!
# The variational functional does not grow in expectation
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

theorem Split.carry (hs : Split p a b) (ht : Trial W P p K f) :
    ex W a (Erasure.margin W b f) (fun X =>
      action W P b (afterSet K X) (Erasure.blue W b f X)) ≤ action W P p K f := by
  have ha := hs.margin ht.prob
  have hl : ex W a (Erasure.margin W b f)
      (fun X => log (mass W (P/16) (afterSet K X))) ≤ log (mass W (P/16) K) := by
    refine ha.upper (fun X hx hh => ?_)
    have hi : 0 < P / 16 := by linarith [ht.times.pos]
    have hu : P / 16 < 1 := by linarith [ht.times.small]
    have hg := ht.ideal.after (hs.inside ht _ hx hh)
    exact log_le_log (mass_pos hg hi hu) (mass_le hi hu (filter_subset _ _))
  unfold action
  rw [ex_plus,ex_minus,ex_scale,ex_scale]
  linarith [hs.thin_chain ht.prob,hs.chain ht.prob,ent_nn ha]

theorem Split.future_ent (hs : Split p a b) (ht : Trial W P p K f) :
    ex W a (Erasure.margin W b f) (fun X => ent W b (Erasure.blue W b f X)) ≤
      2 * action W P p K f := by
  linarith [hs.chain ht.prob,ent_nn (hs.margin ht.prob),ht.lower]

end
end Flagship.Containers.Routing.Erasure
