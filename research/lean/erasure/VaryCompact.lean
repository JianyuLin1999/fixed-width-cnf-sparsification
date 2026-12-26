import VaryAction

/-!
# A compact box for the density minimization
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

theorem cont_avg {A : Type v} [TopologicalSpace A]
    (W : Finset V) (p : ℝ) {F : A → Finset V → ℝ}
    (h : ∀ X, Continuous (fun x => F x X)) :
    Continuous (fun x => avg W p (F x)) := by
  unfold avg
  exact continuous_finsetSum _ (fun X _ => continuous_const.mul (h X))

theorem cont_ent {A : Type v} [TopologicalSpace A]
    (W : Finset V) (p : ℝ) {F : A → Finset V → ℝ}
    (h : ∀ X, Continuous (fun x => F x X)) :
    Continuous (fun x => ent W p (F x)) := by
  unfold ent ex
  exact cont_avg W p (F:=fun x X => F x X * log (F x X))
    (fun X => continuous_mul_log.comp (h X))

variable [DecidableEq V]

theorem cont_action (W : Finset V) (P p : ℝ) (K : Graph V) :
    Continuous (action W P p K) := by
  have h₁ : Continuous (ent W p) :=
    cont_ent W p (F:=fun f => f) (fun X => continuous_apply X)
  have h₂ : Continuous (fun f => ent W (p*eighth) (proj W p eighth f)) := by
    apply cont_ent
    intro X
    exact cont_avg W (remProb p (p*eighth)) (F:=fun (f : Finset V → ℝ) Y => f (X ∪ Y)) (fun Y => continuous_apply _)
  exact (h₁.sub (continuous_const.mul h₂)).add continuous_const

def box (W : Finset V) (p : ℝ) (K : Graph V) :=
  (Set.univ.pi (fun X => Set.Icc (0:ℝ) (if X ∈ K then 1/cell W p X else 0))) ∩
    {f | avg W p f = 1}

theorem box_compact (W : Finset V) (p : ℝ) (K : Graph V) :
    IsCompact (box W p K) := by
  apply IsCompact.inter_right (isCompact_univ_pi (fun X => isCompact_Icc))
  exact isClosed_eq (cont_avg W p (F:=fun f => f) (fun X => continuous_apply X)) continuous_const

theorem box_trial (ht : Room P p) (hk : IdealOn W K) (h : f ∈ box W p K) :
    Trial W P p K f := by
  have hx := Set.mem_univ_pi.mp h.1
  refine ⟨ht,hk,⟨ht.hp,ht.lt,(fun X _ => (hx X).1),h.2⟩,?_⟩
  intro X _ hu
  by_contra hn
  have hv := (hx X).2
  rw [if_neg hn] at hv
  exact (not_le.mpr hu) hv

end
end Flagship.Containers.Routing.Erasure
