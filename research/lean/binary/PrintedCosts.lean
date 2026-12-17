import PrintedModel

/-!
# Upper and lower bounds with the stated quantifiers
-/
namespace Flagship.Binary.Paper
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


theorem from_partition {P : Resource} (hd : 0 ≤ C)
    (ha : ∀ᶠ n : ℕ in atTop, ∀ F : CNF n, width 2 F →
      ∃ (M : ℕ) (G : Fin M → CNF n), (M:ℝ) ≤ (2:ℝ)^(ε*n) ∧
        covered G = sol F ∧ ∀ i, width 2 (G i) ∧ P n (G i) C) :
    Possible P ε C := by
  obtain ⟨n₀,hn⟩ := eventually_atTop.1 ha
  refine ⟨hd,1,0,n₀,by norm_num,fun n h F hf _ => ?_⟩
  simpa using hn n h F hf

theorem all_costs (hu : JointAt ε D) (hd : 0 ≤ D) :
    Possible count ε D ∧ Possible slots ε (2*D) ∧
    Possible sign ε (8*D) ∧ Possible variableCost ε (8*D) := by
  refine ⟨from_partition hd ?_,from_partition (by positivity) ?_,
    from_partition (by positivity) ?_,from_partition (by positivity) ?_⟩
  all_goals
    filter_upwards [hu] with n hn
    intro F hw
    obtain ⟨M,G,hM,he,_,h⟩ := hn F hw
    refine ⟨M,G,hM,he,fun i => ⟨(h i).1.1,?_⟩⟩
  · exact (h i).1.2.1
  · exact (h i).2.1
  · exact (h i).1.2.2
  · exact (h i).2.2

theorem count_floor (hr : Resists ε D R) (ha : Possible count ε C) : D ≤ C := by
  obtain ⟨n,hn,F,G,_,hw,hb⟩ := force hr ha
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  exact hw.1.le.trans ((Nat.cast_le.mpr (card_le_card inter_subset_left)).trans hb)

theorem slots_floor (hr : Resists ε D R) (ha : Possible slots ε C) : 2*D ≤ C := by
  obtain ⟨n,hn,F,G,hf,hw,hb⟩ := force hr ha
  exact le_of_mul_le_mul_left ((hw.slots hf).le.trans hb) (by positivity)

theorem sign_floor (hr : Resists ε D R) (ha : Possible sign ε C) : R ≤ C := by
  obtain ⟨n,hn,F,G,_,⟨_,v,hv⟩,hb⟩ := force hr ha
  exact hv.le.trans ((Nat.cast_le.mpr (degree_mono inter_subset_left _)).trans (hb _))

theorem variable_floor (hr : Resists ε D R) (ha : Possible variableCost ε C) : R ≤ C := by
  obtain ⟨n,hn,F,G,_,⟨_,v,hv⟩,hb⟩ := force hr ha
  have hm : degree (G ∩ F) (v,true) ≤ Containers.variableOcc G v :=
    (degree_mono inter_subset_left _).trans (Nat.le_add_right _ _)
  exact hv.le.trans ((Nat.cast_le.mpr hm).trans (hb v))

end
end Flagship.Binary.Paper
