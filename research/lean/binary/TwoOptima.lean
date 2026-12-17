import TwoResources

/-!
# Infima in the original polynomial-overlap model
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


theorem feasible_mono (h : Feasible 2 ε D) (hd : D ≤ R) : Feasible 2 ε R := by
  obtain ⟨P,hp,h⟩ := h
  refine ⟨P,hp,?_⟩
  filter_upwards [h] with n hn
  intro F hw
  obtain ⟨M,G,hM,he,hv⟩ := hn F hw
  exact ⟨M,G,hM,he,fun i => ⟨(hv i).1,
    (hv i).2.trans (mul_le_mul_of_nonneg_left hd (by positivity))⟩⟩

theorem slots_mono (h : SlotsAt ε D) (hd : D ≤ R) : SlotsAt ε R := by
  obtain ⟨P,hp,h⟩ := h
  refine ⟨P,hp,?_⟩
  filter_upwards [h] with n hn
  intro F hw
  obtain ⟨M,G,hM,he,hv⟩ := hn F hw
  exact ⟨M,G,hM,he,fun i => ⟨(hv i).1,
    (hv i).2.trans (mul_le_mul_of_nonneg_left hd (by positivity))⟩⟩

theorem peak_mono (h : PeakAt ε D) (hd : D ≤ R) : PeakAt ε R := by
  obtain ⟨P,hp,h⟩ := h
  refine ⟨P,hp,?_⟩
  filter_upwards [h] with n hn
  intro F hw
  obtain ⟨M,G,hM,he,hv⟩ := hn F hw
  exact ⟨M,G,hM,he,fun i => ⟨(hv i).1,fun l => ((hv i).2 l).trans hd⟩⟩

def optimum (P : ℝ → ℝ → Prop) (ε : ℝ) : ℝ := sInf {v | P ε v}

theorem bracket {P : ℝ → ℝ → Prop} (hu : P ε R) (hl : ∀ v, P ε v → D ≤ v) :
    D ≤ optimum P ε ∧ optimum P ε ≤ R :=
  ⟨le_csInf ⟨R,hu⟩ hl,csInf_le ⟨D,fun x => hl x⟩ hu⟩

def Squeezed (P : ℝ → ℝ → Prop) (ε α C : ℝ) :=
  (1-α)*C*scale ε ≤ optimum P ε ∧ optimum P ε ≤ (1+α)*C*scale ε

theorem brackets (ha : 0 < α) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, Squeezed (Feasible 2) ε α (1/8) ∧ Squeezed SlotsAt ε α (1/4) ∧
      Squeezed PeakAt ε α 1 ∧ Squeezed VariableAt ε α 1 := by
  filter_upwards [joint_upper ha,density_lower ha,peak_lower ha] with ε hu hd hr
  obtain ⟨hf,hs,hp,hv⟩ := hu.all
  have hf' := bracket (D := (1-α)*scale ε/8) hf
    (fun _ h => le_of_not_ge (fun he => hd.density (feasible_mono h he)))
  have hs' := bracket (D := 2*((1-α)*scale ε/8)) hs
    (fun _ h => le_of_not_ge (fun he => hd.slots (slots_mono h he)))
  have hp' := bracket (D := (1-α)*scale ε) hp
    (fun _ h => le_of_not_ge (fun he => hr.peak (peak_mono h he)))
  have hv' := bracket (D := (1-α)*scale ε) hv
    (fun _ h => le_of_not_ge (fun he => hr.peak (peak_mono (variable_peak h) he)))
  unfold Squeezed
  refine ⟨?_,?_,?_,?_⟩
  · constructor <;> linarith only [hf'.1,hf'.2]
  · constructor <;> linarith only [hs'.1,hs'.2]
  · constructor <;> linarith only [hp'.1,hp'.2]
  · constructor <;> linarith only [hv'.1,hv'.2]

end
end Flagship.Binary
