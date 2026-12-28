import JointReserve

/-!
# Integer accounting for an ordered family of tests
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {A W U X Y S F E D B Z : Finset V} {v₀ u₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

variable {H G : Graph V}
open Dyad Dyad.Exact Dyad.Exact.Edit

variable {D₀ : V → Finset V} {g : I → Finset V}


/-- The unit of payment is removed from both branches, even when
the two positive and negative classes have different cardinalities. -/
theorem joint_binary (hw : ∀ v, 0 < w v) (b : I → ℕ)
    (he : orderedTests U J f D₀)
    (hs : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∃ v ∈ U, ¬(v ∈ f i ↔ v ∈ f j))
    (hn : ∀ v ∈ U, ∀ j ∈ J, v ∉ f j → D₀ v ⊆ f j ∧ Disjoint (g j) (D₀ v))
    (hg : ∀ j ∈ J, g j ⊆ f j) (hh : funded w A U J f D₀)
    (hb : ∀ j ∈ J, (b j:ℝ) + mass w (A \ g j) < m + 1) :
    ∑ j ∈ J, 2^(b j) ≤ (2:ℕ)^m := by
  induction m using Nat.strong_induction_on generalizing J A with
  | h m ih =>
    by_cases hc : J.card ≤ 1
    · have hl (j) (hj : j ∈ J) : (2:ℕ)^b j ≤ 2^m := by
        have ht : 0 ≤ mass w (A \ g j) := sum_nonneg fun v _ => (hw v).le
        have hx : (b j:ℝ) < (m:ℝ) + 1 := by linarith only [hb j hj,ht]
        have hu : b j < m+1 := by exact_mod_cast hx
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have hh' := sum_le_sum hl
      rw [sum_const,smul_eq_mul] at hh'
      exact hh'.trans ((Nat.mul_le_mul_right _ hc).trans_eq (one_mul _))
    obtain ⟨v,hv,ht,hsep⟩ := he.pivot hs (by omega)
    have hn' (j) (hj : j ∈ J) (hj' : v ∉ f j) := (hn v hv j hj hj').1
    have hd (j) (hj : j ∈ J) : (b j:ℝ) + mass w ((A \ D₀ v) \ g j) < m := by
      have hi := hh.cost hw hv ht hj (hg j hj) (fun h => (hn v hv j hj h).2)
      linarith only [hi,hb j hj]
    have hm : 0 < m := by
      obtain ⟨j,hj,_⟩ := ht.1
      have h₁ : 0 ≤ mass w ((A \ D₀ v) \ g j) := sum_nonneg fun u _ => (hw u).le
      have h₂ : (0:ℝ) < m := by linarith only [hd j hj,h₁,Nat.cast_nonneg (α:=ℝ) (b j)]
      exact_mod_cast h₂
    have branch (P : Finset I) (hp : P ⊆ J) (hf : funded w (A \ D₀ v) U P f D₀) :
        ∑ j ∈ P, 2^(b j) ≤ (2:ℕ)^(m-1) := by
      refine ih (m-1) (by omega) (he.restrict hp)
        (fun i hi j hj => hs i (hp hi) j (hp hj))
        (fun u hu j hj => hn u hu j (hp hj)) (fun j hj => hg j (hp hj)) hf ?_
      intro j hj
      rw [Nat.cast_sub hm,Nat.cast_one,sub_add_cancel]
      exact hd j (hp hj)
    let P := J.filter fun j => v ∈ f j
    let Q := J.filter fun j => ¬v ∈ f j
    have hp : P ⊆ J := filter_subset _ _
    have hq : Q ⊆ J := filter_subset _ _
    have ha := branch P hp (hh.next hp hn' (Or.inr hsep))
    have hc' := branch Q hq (hh.next hq hn' (Or.inl fun _ hj => (mem_filter.mp hj).2))
    have hu := Nat.add_le_add ha hc'
    unfold P Q at hu
    rw [sum_filter_add_sum_filter_not,←mul_two,←pow_succ,Nat.sub_add_cancel hm] at hu
    exact hu

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
