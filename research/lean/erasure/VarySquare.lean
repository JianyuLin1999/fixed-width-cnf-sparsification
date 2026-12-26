import VaryComparison

/-!
# Comparing subideals at the two intensities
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

def limitTo (G : Graph V) (f : Finset V → ℝ) (X : Finset V) := f X * mark G X

theorem Chosen.sub_mass (ht : Chosen W P p K f) (hg : IdealOn W G) :
    0 < ex W p f (mark G) := by
  refine avg_positive_at ht.prob.pos ht.prob.small
    (fun X hx => mul_nonneg (ht.prob.nn _ hx) (mark_nn _ _)) (empty_subset _) ?_
  exact mul_pos (ht.positive ht.ideal.empty) (mark_pos.mpr hg.empty)

theorem Chosen.restrict (ht : Chosen W P p K f) (hg : IdealOn W G) :
    Trial W P p G (unitize W p (limitTo G f)) ∧
    cost W p (unitize W p (limitTo G f)) f = -log (ex W p f (mark G)) := by
  have hm : 0 < avg W p (limitTo G f) := ht.sub_mass hg
  let g := unitize W p (limitTo G f)
  have hn : Density W p g := normal ht.prob.pos ht.prob.small
    (fun X hx => mul_nonneg (ht.prob.nn _ hx) (mark_nn _ _)) hm
  have hs : Supports W (limitTo G f) g := fun _ _ hu => (normal_pos hm).mp hu
  have hi : Inside W G g := fun X hx hu => mark_pos.mp
    (pos_of_mul_pos_right (hs X hx hu) (ht.prob.nn _ hx))
  refine ⟨⟨ht.times,hg,hn,hi⟩,?_⟩
  have he := normal_log hn hs hm
  have hl : ex W p g (fun X => log (limitTo G f X)) =
      ex W p g (fun X => log (f X)) :=
    ex_congr (fun X hx hu => by simp [limitTo,mark,hi X hx hu]) hn
  rw [hl] at he
  change ent W p g = _ - log (ex W p f (mark G)) at he
  change ent W p g - ex W p g (fun X => log (f X)) = _
  linarith

theorem Chosen.square (ht : Chosen W P p K f) (hs : G ⊆ K) (hg : IdealOn W G) :
    ex W p f (mark G) ≤ (mass W (P/16) G / mass W (P/16) K)^2 := by
  obtain ⟨hu,he⟩ := ht.restrict hg
  have hl := ht.compare hs hu
  rw [he] at hl
  have hn := cost_nn (hu.prob.proj e_pos e_lt) (ht.prob.proj e_pos e_lt)
    (ht.carries hs hu)
  have hp : 0 < P/16 := by linarith [ht.times.pos]
  have hp' : P/16 < 1 := by linarith [ht.times.small]
  have h₁ := mass_pos hg hp hp'
  have h₂ := mass_pos ht.ideal hp hp'
  rw [←log_le_log_iff (ht.sub_mass hg) (pow_pos (div_pos h₁ h₂) _),
    log_pow,log_div h₁.ne' h₂.ne',Nat.cast_ofNat]
  linarith

end
end Flagship.Containers.Routing.Erasure
