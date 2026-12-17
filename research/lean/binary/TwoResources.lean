import JointSharp

/-!
# Charging the number of literal slots and the total degree of a variable
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


def SlotsAt (ε A : ℝ) : Prop :=
  ∃ P, PolyBound P ∧ ∀ᶠ n : ℕ in atTop, ∀ F : CNF n, width 2 F →
    ∃ (M : ℕ) (G : Fin M → CNF n), (M:ℝ) ≤ P n * (2:ℝ)^(ε*n) ∧ covered G = sol F ∧
    ∀ i, width 2 (G i) ∧ (Containers.literalCount (G i):ℝ) ≤ n*A

def VariableAt (ε R : ℝ) : Prop :=
  ∃ P, PolyBound P ∧ ∀ᶠ n : ℕ in atTop, ∀ F : CNF n, width 2 F →
    ∃ (M : ℕ) (G : Fin M → CNF n), (M:ℝ) ≤ P n * (2:ℝ)^(ε*n) ∧ covered G = sol F ∧
    ∀ i, width 2 (G i) ∧ ∀ v, (Containers.variableOcc (G i) v:ℝ) ≤ R

theorem JointAt.all (ha : JointAt ε D) :
    Feasible 2 ε D ∧ SlotsAt ε (2*D) ∧ PeakAt ε (8*D) ∧ VariableAt ε (8*D) := by
  have hu : PartitionAt ε D (8*D) := by
    filter_upwards [ha] with n hn
    intro F hw
    obtain ⟨M,G,hM,he,hd,h⟩ := hn F hw
    exact ⟨M,G,hM,he,fun i => (h i).1,hd⟩
  have hp : PolyBound (fun _ => 1) := ⟨1,0,zero_le_one,Eventually.of_forall fun _ => by simp⟩
  refine ⟨(both hu).1,⟨_,hp,?_⟩,(both hu).2,⟨_,hp,?_⟩⟩
  · filter_upwards [ha] with n hn
    intro F hw
    obtain ⟨M,G,hM,he,_,h⟩ := hn F hw
    exact ⟨M,G,by simpa,he,fun i => ⟨(h i).1.1,(h i).2.1⟩⟩
  · filter_upwards [ha] with n hn
    intro F hw
    obtain ⟨M,G,hM,he,_,h⟩ := hn F hw
    exact ⟨M,G,by simpa,he,fun i => ⟨(h i).1.1,(h i).2.2⟩⟩

theorem variable_peak (h : VariableAt ε R) : PeakAt ε R := by
  obtain ⟨P,hp,h⟩ := h
  refine ⟨P,hp,?_⟩
  filter_upwards [h] with n hn
  intro F hw
  obtain ⟨M,G,hM,he,hv⟩ := hn F hw
  refine ⟨M,G,hM,he,fun i => ⟨(hv i).1,?_⟩⟩
  rintro ⟨v,b⟩
  refine le_trans (Nat.cast_le.mpr ?_) ((hv i).2 v)
  change degree (G i) (v,b) ≤ degree (G i) (v,true) + degree (G i) (v,false)
  cases b <;> omega

theorem Witness.slots (ha : Witness F G D R) (hf : positiveInput 2 F) :
    n*(2*D) < (Containers.literalCount G:ℝ) := by
  have hl : 2*(G ∩ F).card ≤ Containers.literalCount G := by
    calc
      _ = ∑ _c ∈ G ∩ F, 2 := by simp [mul_comm]
      _ = ∑ c ∈ G ∩ F, c.card :=
        sum_congr rfl (fun _ hc => (hf.1 _ (mem_inter.mp hc).2).1.symm)
      _ ≤ _ := sum_le_sum_of_subset inter_subset_left
  have ht : 2*((G ∩ F).card:ℝ) ≤ (Containers.literalCount G:ℝ) := by exact_mod_cast hl
  linarith only [ha.1,ht]

theorem Resists.slots (hr : Resists ε D R) : ¬ SlotsAt ε (2*D) := by
  rintro ⟨P,hp,h⟩
  obtain ⟨n,⟨F,hf,hl⟩,hn⟩ := ((hr.exact hp).and_eventually h).exists
  obtain ⟨M,V,hM,he,hv⟩ := hn F (fun c hc => (hf.1 c hc).1.le)
  obtain ⟨i,hi⟩ := hl M V hM he (fun i => (hv i).1)
  exact (hi.slots hf).not_ge (hv i).2

end
end Flagship.Binary
