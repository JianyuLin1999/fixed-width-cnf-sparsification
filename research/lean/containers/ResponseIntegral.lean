import GateSlope

/-!
# A two-rate comparison by the mean value theorem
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

theorem pressure_up (ha : 0 ≤ a) (ht : a ≤ t) (W : Finset V) (J : V → Graph V) :
    pressure W a J ≤ pressure W t J := by
  unfold pressure
  have hu : 0 ≤ t-a := sub_nonneg.mpr ht
  have he := law_union W a (t-a) (alerts W J)
  rw [add_sub_cancel] at he
  rw [←he]
  apply law_mono ha
  intro X _
  rw [←law_const W (t-a) (alerts W J X)]
  exact law_mono hu fun Y _ => alerts_mono W J (subset_union_left (s₂:=Y))

theorem loss_positive_base (hb : Based H W) (ha : 0 ≤ a) :
    0 ≤ loss (odds a) H W := by
  have h₁ : law W a (okay H) ≤ 1 := by
    rw [←law_const W a 1]
    refine law_mono ha fun X _ => ?_
    unfold okay
    split <;> norm_num
  obtain ⟨hx,he⟩ := log_okay (fun E hm => (hb E hm).1) ha W
  have hh := Real.log_le_log hx h₁
  rw [he,Real.log_one] at hh
  exact neg_nonpos.mp hh

/-- The instantaneous comparison only needs to hold on the open interval. -/
theorem response_interval (hb : Based H W) (ha : 0 < a) (ht : a < t)
    (h : ∀ u ∈ Set.Ioo a t, ∃ J, Points W H J ∧ pressure W u J ≤ instant H W u) :
    ∃ J, Points W H J ∧ (t-a) * pressure W a J ≤ loss (odds t) H W - loss (odds a) H W := by
  have hf (u) (hu : a ≤ u) := loss_rate (fun E he => (hb E he).1) (ha.trans_le hu) W
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope
    (fun x => loss (odds x) H W) (instant H W) ht
    (fun x hx => (hf _ hx.1).continuousAt.continuousWithinAt)
    (fun x hx => hf x hx.1.le)
  obtain ⟨J,hj,hp⟩ := h u hu
  refine ⟨J,hj,?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ (sub_pos.mpr ht)).mp
    ((pressure_up ha.le hu.1.le W J).trans (hp.trans_eq he))

theorem gate_interval (h : MatModel H W) (hb : Based H W) (ha : 0 < a) (ht : a < t) :
    ∃ J, Points W H J ∧ (t-a) * pressure W a J ≤ loss (odds t) H W - loss (odds a) H W :=
  response_interval hb ha ht fun _ hu => gate_derivative h hb (ha.trans hu.1)


end
end Flagship.Containers.Routing
