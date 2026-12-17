import AxisThreshold

/-!
# A packet cannot silently implement many prescribed implications
-/
namespace Flagship.Folded
open Finset Filter Function Polynomial
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w : ℕ}


variable [Fact p.Prime] {γ : ZMod p}

variable {v w z x y : Point p K} {i j : ZMod p} {D : Finset (ZMod p)}

variable {ι : Type*} {e g : ι → Point p K} {A : Finset ι} {B : Finset (Point p K)}
variable {I I' : Finset (ZMod p)}

/-- Constants t,K,J,b precede the choice of the field. -/
structure Mix (D : Finset (ZMod p)) (K h t u : ℕ) : Prop where
  dimension : 0 < K
  proportion : p^(K+1) ≤ 2^(K+1)*h
  split : ∃ (I I' : Finset (ZMod p)) (J b : ℕ), I ⊆ D ∧ I' ⊆ D ∧ Disjoint I I' ∧
    I.card = J ∧ I'.card = J ∧ 2*b*K*(2^(K+1)*(2*t)) < J ∧
    p^(K+1) ≤ b*u^(K+1) ∧ 2*b*J*D.card ≤ p

theorem Mix.small (hm : Mix D K h t u) (he : Injective e) (ha : h ≤ t*A.card)
    (hg : ∀ v ∈ A, e v ≠ g v) (hc : Closed D e g A B) : B.card < u^(K+1) := by
  obtain ⟨I,I',J,b,hI,hI',hdis,hj,hj',hJ,hb,hp⟩ := hm.split
  have hh (L : Finset (ZMod p)) (hL : L ⊆ D) (hw : L.card = J)
      (hsize : A.card ≤ 2*(escapes L e g A).card) : B.card < u^(K+1) := by
    have h₀ := hc.restrict (show escapes L e g A ⊆ A from filter_subset _ _)
    obtain ⟨s,hs,hr⟩ := h₀.estimate hm.dimension he hL (fun _ hv => (mem_filter.mp hv).2)
    rw [hw] at hs hr
    have hmass : p^(K+1) ≤ 2^(K+1)*(2*t)*(escapes L e g A).card := by
      have h₁ := Nat.mul_le_mul_left (2^(K+1)) (ha.trans (Nat.mul_le_mul_left t hsize))
      exact hm.proportion.trans (h₁.trans_eq (by ring))
    have := (Fact.out : p.Prime).pos
    exact integer_extent (by positivity) hs hr hJ hmass hb hp rfl
  have hd := split_labels hdis hm.dimension hg
  by_cases h : A.card ≤ 2*(escapes I e g A).card
  · exact hh I hI hj h
  exact hh I' hI' hj' (by omega)

theorem Mix.missing (hm : Mix D K h t u) (he : Injective e) (ha : h ≤ t*A.card)
    (hc : ∀ z ∈ B, ∀ v ∈ A, e v ∉ packet D z) : B.card < u^(K+1) := by
  let g := fun v => e v + (fun _ => (1:ZMod p))
  refine hm.small (g:=g) he ha ?_ (fun z hz v hv h => False.elim (hc z hz v hv h))
  intro v _ hh
  have heq := congrFun hh 0
  simp [g] at heq

end
end Flagship.Folded
