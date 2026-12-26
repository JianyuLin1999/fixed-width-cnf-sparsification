import VaryCompact

/-!
# Removing unused coordinates of the density vector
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

theorem ent_congr (h : ∀ X ⊆ W, f X = g X) (p : ℝ) :
    ent W p f = ent W p g :=
  avg_congr (fun X hx => by dsimp only; rw [h X hx]) p

theorem Density.bound (hf : Density W p f) (hx : X ⊆ W) :
    f X ≤ 1 / cell W p X := by
  have hh : cell W p X * f X ≤ avg W p f :=
    single_le_sum (f:=fun Y => cell W p Y * f Y) (s:=W.powerset)
      (fun Y hy => mul_nonneg (cell_pos hf.pos hf.small _ _).le
        (hf.nn _ (mem_powerset.mp hy))) (mem_powerset.mpr hx)
  rwa [le_div_iff₀' (cell_pos hf.pos hf.small _ _),←hf.one]

variable [DecidableEq V]

theorem action_congr (h : ∀ X ⊆ W, f X = g X) (P p : ℝ) (K : Graph V) :
    action W P p K f = action W P p K g := by
  unfold action
  rw [ent_congr h]
  have he : ∀ X ⊆ W, proj W p eighth f X = proj W p eighth g X :=
    fun _ hx => avg_congr (fun _ hy => h _ (union_subset hx hy)) _
  rw [ent_congr he]

theorem in_box (ht : Trial W P p K f) :
    ∃ g ∈ box W p K, action W P p K g = action W P p K f := by
  let g := fun X => if X ∈ K then f X else 0
  have he : ∀ X ⊆ W, g X = f X := by
    intro X hx
    by_cases hm : X ∈ K
    · simp [g,hm]
    have hn : f X = 0 := le_antisymm (le_of_not_gt fun h => hm (ht.inside _ hx h))
      (ht.prob.nn _ hx)
    simp [g,hn]
  refine ⟨g,⟨Set.mem_univ_pi.mpr ?_,(avg_congr he p).trans ht.prob.one⟩,action_congr he _ _ _⟩
  intro X
  by_cases hx : X ∈ K
  · rw [if_pos hx,he X (ht.ideal.ground hx)]
    exact ⟨ht.prob.nn _ (ht.ideal.ground hx),ht.prob.bound (ht.ideal.ground hx)⟩
  simp [g,hx]

theorem local_min (ht : Room P p) (hk : IdealOn W K) :
    ∃ f, Trial W P p K f ∧ ∀ g, Trial W P p K g →
      action W P p K f ≤ action W P p K g := by
  obtain ⟨g,hg,_⟩ := in_box (initial_trial ht hk).1
  obtain ⟨f,hf,hm⟩ := (box_compact W p K).exists_isMinOn ⟨g,hg⟩
    (cont_action W P p K).continuousOn
  refine ⟨f,box_trial ht hk hf,fun l hl => ?_⟩
  obtain ⟨u,hu,he⟩ := in_box hl
  rw [←he]
  exact hm hu

end
end Flagship.Containers.Routing.Erasure
