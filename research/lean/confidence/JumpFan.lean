import JumpInequality
import SpectrumMoving

/-!
# A persistent arrangement of near-optimal columns
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Onset
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable {L R S₀ : Finset I} {i₀ j₀ : I} {u : I → ℝ} {f g : Finset I → ℝ}
open Filter Topology

def theta (m : ℕ) := (1:ℝ)+1/(m:ℝ)

def tol (m : ℕ) := 1 / (1000*((m:ℝ)+1)^2)

def Fan (m : ℕ) (w : V → ℝ) (C : Fin (m+2) → Finset V) :=
  ∃ o, Light w (univ.erase o) (outer (C o) C) (tol m)

theorem Fan.transfer {C : Fin (m+2) → Finset V} {D : Fin (m+2) → Finset I}
    (h : Fan m w C)
    (ha : ∀ i j, mass w (C i \ C j) = mass u (D i \ D j))
    (hb : ∀ i j k, mass w ((C i \ C k) ∩ (C j \ C k)) =
      mass u ((D i \ D k) ∩ (D j \ D k))) : Fan m u D := by
  obtain ⟨o,h⟩ := h
  refine ⟨o,h.pos,h.small,?_,?_⟩
  · intro i hi
    unfold outer
    rw [←ha]
    exact h.large i hi
  intro i hi j hj hne
  unfold outer
  rw [←hb]
  exact h.thin i hi j hj hne

theorem Fan.eventually {C : Fin (m+2) → Finset V} {p : ℕ → V → ℝ}
    (h : Fan m w C) (hu : Tendsto p atTop (𝓝 w)) :
    ∀ᶠ k in atTop, Fan m (p k) C := by
  obtain ⟨o,h⟩ := h
  let S := univ.erase o
  let A := outer (C o) C
  have h₁ : ∀ᶠ k in atTop, ∀ i ∈ S, 1-tol m < mass (p k) (A i) :=
    (eventually_all_finset S).mpr fun i hi =>
      (mass_tendsto hu _).eventually (Ioi_mem_nhds (h.large i hi))
  have h₂ : ∀ᶠ k in atTop, ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      mass (p k) (A i ∩ A j) < tol m := by
    refine (eventually_all_finset S).mpr fun i hi =>
      (eventually_all_finset S).mpr fun j hj => ?_
    by_cases hne : i = j
    · exact Eventually.of_forall fun _ hn => (hn hne).elim
    exact ((mass_tendsto hu _).eventually (Iio_mem_nhds (h.thin i hi j hj hne))).mono
      fun _ hk _ => hk
  exact (h₁.and h₂).mono fun _ hk => ⟨o,h.pos,h.small,hk.1,hk.2⟩

theorem fan_exact {C : Fin (m+2) → Finset V} (hm : 2 ≤ m) (hw : ∀ z, 0 < w z)
    (hr : ranked H W (m+1)) (hc : Costly H w (theta m)) (hi : Injective C)
    (hp : ∀ i, Pure H W w (theta m) (C i)) : Fan m w C := by
  have hk : (univ : Finset (Fin (m+2))).card = m+1+1 := by simp
  obtain ⟨o,ho,_,hs⟩ := star hw (by omega) hk hr hc hi (fun i _ => hp i)
    (fraction (by omega)).le (fraction_lt hm)
  have he : 0 < tol m := by unfold tol; positivity
  refine ⟨o,he,?_,?_,?_⟩
  · rw [card_erase_of_mem ho,hk,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    unfold tol
    field_simp
    exact le_rfl
  · intro i hi
    unfold outer
    rw [(hs.1 i hi).2]
    linarith
  intro i hi j hj hne
  unfold outer
  rw [(hs.2 i hi j hj hne).2]
  exact he

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
