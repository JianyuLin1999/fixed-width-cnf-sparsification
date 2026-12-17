import ResponseSlope

/-!
# Designations at the instantaneous logarithmic rate
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {L : ℕ → Finset V} {D : Finset ℕ} {σ : Finset ℕ → Prop} {o : ℕ → ℕ}
  {Q : ℕ → Finset V → Prop} {P : Finset V → Prop} {T : Finset V}
  {w : ℕ → ℝ} {J : ℕ → Finset V → Finset V} {F : Finset V → Finset V}

theorem Designates.charge (h : Designates P U F) (he : ∀ X ⊆ W, Legal H X ↔ P X)
    (hb : Based H W) (ha : 0 ≤ a) :
    ∃ J, Points W H J ∧ charge W a J ≤ law W a (amount F) := by
  let J : V → Graph V := fun v => H.filter fun E => v ∈ F E
  refine ⟨J,⟨?_,?_⟩,?_⟩
  · intro E hm
    have hh : ¬Legal H E := fun hl => hl E hm Subset.rfl
    have hn := mt ((h.exactness E).mp) (mt (he E (hb E hm).2).mpr hh)
    obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr hn
    exact ⟨v,(hb E hm).2 (h.inside E hv),mem_filter.mpr ⟨hm,hv⟩⟩
  · intro v _ E hh
    obtain ⟨he,hv⟩ := mem_filter.mp hh
    exact ⟨h.inside E hv,he⟩
  refine law_mono ha fun X _ => Nat.cast_le.mpr (card_le_card ?_)
  intro v hv
  have hn := (mem_filter.mp hv).2
  unfold Legal at hn
  push Not at hn
  obtain ⟨E,hE,hx⟩ := hn
  exact h.up hx (mem_filter.mp hE).2

theorem model_saving (h : MatModel H W) (hb : Based H W) (ha : 0 ≤ a) :
    ∃ J, Points W H J ∧ accept W a (Legal H) * charge W a J ≤
      saving W a (Legal H) (countOn W) := by
  obtain ⟨P,U,ht,he⟩ := h
  obtain ⟨F,hf,hs⟩ := (ht.response ha W).weaken ha (fun h₁ h₂ => ht.down h₁ h₂) (subset_union_left (s₂:=W))
  obtain ⟨J,hj,hu⟩ := hf.charge he hb ha
  have hn (X : Finset V) (hx : X ⊆ W) : testFn (Legal H) X = testFn P X := by
    simp only [testFn,he X hx]
  have hh (X : Finset V) (hx : X ⊆ W) : countOn W X = countOn (U ∪ W) X := by
    rw [countOn,countOn,inter_eq_right.mpr hx,inter_eq_right.mpr (hx.trans subset_union_right)]
  refine ⟨J,hj,?_⟩
  have ha' : accept W a (Legal H) = accept W a P := law_congr hn _
  have h₁ : saving W a (Legal H) (countOn W) = saving W a P (countOn (U ∪ W)) := by
    rw [saving,saving,ha',law_congr hh a]
    exact congrArg (_ - ·) (law_congr (fun X hx => congrArg₂ (· * ·) (hn X hx) (hh X hx)) a)
  rw [h₁,ha']
  exact (mul_le_mul_of_nonneg_left hu (accept_nonneg ha _ _)).trans hs

theorem gate_derivative (h : MatModel H W) (hb : Based H W) (ha : 0 < a) :
    ∃ J, Points W H J ∧ pressure W a J ≤ instant H W a := by
  obtain ⟨J,hj,hu⟩ := model_saving h hb ha.le
  have hp : 0 < accept W a (Legal H) := (log_okay (fun E he => (hb E he).1) ha.le W).1
  refine ⟨J,hj,(le_div_iff₀ (mul_pos (chance_pos ha) hp)).mpr ?_⟩
  rw [pressure_cost _ hj] at hu
  linarith


end
end Flagship.Containers.Routing
