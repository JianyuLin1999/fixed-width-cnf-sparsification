import Containers

/-!
# A capacitated transportation problem on two finite sets
-/
namespace Flagship.Containers.Routing.Capacity
open Finset
open scoped Classical
noncomputable section
variable {I J : Type*} {L : Finset I} {R : Finset J}
variable {a : I → ℝ} {b : J → ℝ} {c f g : I → J → ℝ}
variable {i k : I} {j : J} {x y : ℝ}

def value (L : Finset I) (R : Finset J) (f : I → J → ℝ) :=
  ∑ i ∈ L, ∑ j ∈ R, f i j

def Feasible (L : Finset I) (R : Finset J) (a : I → ℝ) (b : J → ℝ)
    (c f : I → J → ℝ) : Prop :=
  (0 ≤ f ∧ f ≤ c) ∧
    (∀ i ∈ L, ∑ j ∈ R, f i j ≤ a i) ∧ ∀ j ∈ R, ∑ i ∈ L, f i j ≤ b j

def Best (L : Finset I) (R : Finset J) (a : I → ℝ) (b : J → ℝ)
    (c f : I → J → ℝ) : Prop :=
  Feasible L R a b c f ∧ ∀ g, Feasible L R a b c g → value L R g ≤ value L R f

theorem maximum (ha : ∀ i ∈ L, 0 ≤ a i) (hb : ∀ j ∈ R, 0 ≤ b j) (hc : 0 ≤ c) :
    ∃ f, Best L R a b c f := by
  have hclosed : IsClosed {f : I → J → ℝ | (∀ i ∈ L, ∑ j ∈ R, f i j ≤ a i) ∧
      ∀ j ∈ R, ∑ i ∈ L, f i j ≤ b j} := by
    simp only [Set.ofPred_and, Set.ofPred_forall]
    apply IsClosed.inter
    · exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) continuous_const
    · exact isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) continuous_const
  have hk : IsCompact {f | Feasible L R a b c f} :=
    (isCompact_Icc (a := (0 : I → J → ℝ)) (b := c)).inter_right hclosed
  have hn : Set.Nonempty {f | Feasible L R a b c f} := by
    refine ⟨0,⟨le_refl _,hc⟩,?_,?_⟩
    · simpa using ha
    · simpa using hb
  obtain ⟨f,hf,hm⟩ := hk.exists_isMaxOn hn (show Continuous (value L R) by
    unfold value; fun_prop).continuousOn
  exact ⟨f,hf,fun _ hg => hm hg⟩

theorem blend (hf : Best L R a b c f) (hg : Best L R a b c g) :
    Best L R a b c (fun i j => (f i j+g i j)/2) := by
  have he : value L R (fun i j => (f i j+g i j)/2) = (value L R f+value L R g)/2 := by
    simp only [value,←sum_div,sum_add_distrib]
  refine ⟨⟨⟨?_,?_⟩,?_,?_⟩,?_⟩
  · intro i j
    change 0 ≤ (f i j+g i j)/2
    linarith [show 0 ≤ f i j from hf.1.1.1 i j,show 0 ≤ g i j from hg.1.1.1 i j]
  · intro i j
    linarith [hf.1.1.2 i j,hg.1.1.2 i j]
  · intro i hi
    rw [←sum_div,sum_add_distrib]
    linarith [hf.1.2.1 i hi,hg.1.2.1 i hi]
  · intro j hj
    rw [←sum_div,sum_add_distrib]
    linarith [hf.1.2.2 j hj,hg.1.2.2 j hj]
  · intro h hh
    rw [he]
    linarith [hf.2 h hh,hg.2 h hh]

end
end Flagship.Containers.Routing.Capacity
