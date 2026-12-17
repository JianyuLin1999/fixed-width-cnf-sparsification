import PrintedCosts

/-!
# Four optimal constants when the input must use every variable
-/
namespace Flagship.Binary.Paper
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


theorem bounds (ha : 0 < α) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, Squeezed (Possible count) ε α (1/8) ∧
      Squeezed (Possible slots) ε α (1/4) ∧ Squeezed (Possible sign) ε α 1 ∧
      Squeezed (Possible variableCost) ε α 1 := by
  filter_upwards [joint_upper ha,density_lower ha,peak_lower ha,
    scale_top.eventually_gt_atTop 0] with ε hu hd hr he
  obtain ⟨hf,hs,hp,hv⟩ := all_costs hu (by positivity)
  have hf' := bracket hf (fun _ h => count_floor hd h)
  have hs' := bracket hs (fun _ h => slots_floor hd h)
  have hp' := bracket hp (fun _ h => sign_floor hr h)
  have hv' := bracket hv (fun _ h => variable_floor hr h)
  unfold Squeezed
  refine ⟨?_,?_,?_,?_⟩
  · constructor <;> linarith only [hf'.1,hf'.2]
  · constructor <;> linarith only [hs'.1,hs'.2]
  · constructor <;> linarith only [hp'.1,hp'.2]
  · constructor <;> linarith only [hv'.1,hv'.2]

/-- Literal readings of the four infima, including the input convention,
a nonnegative price, and the explicit term A(1+n)^d in the piece budget. -/
theorem constants :
    Leading (Possible count) (1/8) ∧ Leading (Possible slots) (1/4) ∧
      Leading (Possible sign) 1 ∧ Leading (Possible variableCost) 1 := by
  refine ⟨leading (by norm_num) ?_,leading (by norm_num) ?_,
    leading zero_lt_one ?_,leading zero_lt_one ?_⟩
  · exact fun _ h => (bounds h).mono fun _ he => he.1
  · exact fun _ h => (bounds h).mono fun _ he => he.2.1
  · exact fun _ h => (bounds h).mono fun _ he => he.2.2.1
  exact fun _ h => (bounds h).mono fun _ he => he.2.2.2

end
end Flagship.Binary.Paper
