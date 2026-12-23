import LiftModel

/-!
# Lower bounds under either charging convention
-/
namespace Flagship.Binary.Lift
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l t s M N K T : ℕ} {p q ε ρ δ α β x y C D R B : ℝ}
variable {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}
open Existential Paper
variable {F G : CNF n} {μ : Law n} {a₀ : Fin l → ℕ} {ζ : ℝ} {γ : ℝ → ℝ}
variable {V V' : Piece n b} {full : Bool}
variable {P : Resource} {Q : Cost}

theorem clause_floor (hh : Hard ε (γ ε) (1/2) α) (hu : α < 1)
    (ha : FeasibleAt full clauses γ ε C) : (1-α)*scale ε/8 ≤ C := by
  obtain ⟨n,hn,F,G,_,hw,hb⟩ := (fits_clauses full).force hh (by norm_num) hu ha
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  have h₁ := hw.1.le.trans ((Nat.cast_le.mpr (card_le_card inter_subset_left)).trans hb)
  linarith only [h₁]

theorem literal_floor (hh : Hard ε (γ ε) (1/2) α) (hu : α < 1)
    (ha : FeasibleAt full literals γ ε C) : 2*((1-α)*scale ε/8) ≤ C := by
  obtain ⟨n,hn,F,G,hf,hw,hb⟩ := (fits_literals full).force hh (by norm_num) hu ha
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  have h₁ := (hw.slots hf).le.trans hb
  linarith only [h₁]

theorem sign_floor (hh : Hard ε (γ ε) 1 α) (hu : α < 1)
    (ha : FeasibleAt full signs γ ε C) : (1-α)*scale ε ≤ C := by
  obtain ⟨n,_,F,G,_,⟨_,v,hv⟩,hb⟩ := (fits_signs full).force hh le_rfl hu ha
  simpa using hv.le.trans ((Nat.cast_le.mpr (degree_mono inter_subset_left _)).trans (hb _))

theorem variable_floor (hh : Hard ε (γ ε) 1 α) (hu : α < 1)
    (ha : FeasibleAt full varPeak γ ε C) : (1-α)*scale ε ≤ C := by
  obtain ⟨n,_,F,G,_,⟨_,v,hv⟩,hb⟩ := (fits_variables full).force hh le_rfl hu ha
  have hm : degree (G ∩ F) (v,true) ≤ Containers.variableOcc G v :=
    (degree_mono inter_subset_left _).trans (Nat.le_add_right _ _)
  simpa using hv.le.trans ((Nat.cast_le.mpr hm).trans (hb v))

/-- For a fixed error tolerance the witness allowance may exceed the
number of cover bits by a fixed power of the inverse rate. -/
theorem quantitative (full : Bool) (ha : 0 < α) (hu : α < 1) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ γ : ℝ → ℝ, 0 ≤ γ ε → γ ε ≤ ε^(1-α/512) →
      Squeezed (FeasibleAt full clauses γ) ε α (1/8) ∧
      Squeezed (FeasibleAt full literals γ) ε α (1/4) ∧
      Squeezed (FeasibleAt full signs γ) ε α 1 ∧
      Squeezed (FeasibleAt full varPeak γ) ε α 1 := by
  filter_upwards [joint_upper ha,capped (x := 1/2) (by norm_num) (by norm_num) ha hu,
    capped (x := 1) zero_lt_one le_rfl ha hu,scale_top.eventually_gt_atTop 0]
    with ε he hd hp hs
  intro γ hγ h
  obtain ⟨hf,hL,hr,hv⟩ := all_costs he (by positivity)
  have hf' := bracket ((fits_clauses full).offer hγ hf) (fun _ => clause_floor (hd _ h) hu)
  have hs' := bracket ((fits_literals full).offer hγ hL) (fun _ => literal_floor (hd _ h) hu)
  have hp' := bracket ((fits_signs full).offer hγ hr) (fun _ => sign_floor (hp _ h) hu)
  have hv' := bracket ((fits_variables full).offer hγ hv) (fun _ => variable_floor (hp _ h) hu)
  unfold Squeezed
  refine ⟨?_,?_,?_,?_⟩
  · constructor <;> linarith only [hf'.1,hf'.2]
  · constructor <;> linarith only [hs'.1,hs'.2]
  · constructor <;> linarith only [hp'.1,hp'.2]
  · constructor <;> linarith only [hv'.1,hv'.2]

end
end Flagship.Binary.Lift
