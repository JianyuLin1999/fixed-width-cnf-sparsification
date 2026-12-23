import LiftSeparatedBlocks
import LiftZeros

/-!
# A uniform implication bound with a growing number of directions
-/
namespace Flagship.Folded
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w l N M R C : ℕ}
variable {q B δ α ε ρ x : ℝ}
open Binary
variable [Fact p.Prime] {γ : ZMod p}
variable {D : Finset (ZMod p)} {Z : Fin M → Finset (Point p K)} {e : Fin h → Point p K}
variable {A S : Finset (Fin h)} {U : Finset (Fin M)} {i j : Fin m}
variable {f : Fin h → Fin m × Fin h}
variable {W W' : Finset (Fin m → Fin M)} {I : Finset (Fin m)} {Y : Alphabet h M}

theorem Base.sparse_queries (ha : Base Z D e t u a) (hf : Flat I W q)
    (hw : W.Nonempty) (hi : i ∈ I) (hs : Tolls K h M D.card p a t q)
    (ht : 0 < t) (hh : 0 < h) (hn : p^K ≤ 4*h)
    (he : Queries (letters D Z e) I W i A f) :
    (A.card:ℝ) < (2*↑(3*K:ℕ)+1)*(1/(t:ℝ)*h) := by
  let S := A.filter fun v => (f v).1 ≠ i
  have hs' : S ⊆ A := filter_subset _ _
  have hd : ∀ v ∈ S, (f v).1 ≠ i := fun _ h => (mem_filter.mp h).2
  have hn' := ha.no_internal hf hw hi hs.fixed he
  have h₁ : ((A.filter fun v => (f v).1 = i).card:ℝ) < 1/(t:ℝ)*h := by
    rw [one_div,lt_inv_mul_iff₀ (by positivity)]
    exact_mod_cast hn'
  have h₂ : ∀ j, ((S.filter fun v => (f v).1 = j).card:ℝ) < 3/(t:ℝ)*h := by
    intro j
    rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity),mul_comm _ (t:ℝ)]
    by_cases hj : j = i
    · have hx : (S.filter fun v => (f v).1 = j) = ∅ :=
        filter_eq_empty_iff.mpr fun v hv heq => hd v hv (heq.trans hj)
      rw [hx,card_empty,Nat.cast_zero,mul_zero]
      positivity
    exact_mod_cast ha.one_block hf hw hi hs ht he
      ((filter_subset (fun v => (f v).1 = j) S).trans hs') (fun _ hv => (mem_filter.mp hv).2) hj
  have h₃ := ha.diffuse hf hw hi hs he hs' hd
    (ha.hitting ht hn (show 1/(t:ℝ) ≤ 3/(t:ℝ) by gcongr; norm_num))
    (by positivity) h₂
  have heq := Nat.cast_add (R:=ℝ) (A.filter (fun v => (f v).1 = i)).card S.card
  rw [card_filter_add_card_filter_not] at heq
  push_cast
  simp only [div_eq_mul_inv] at h₁ h₃ ⊢
  linarith only [h₁,h₃,heq]

theorem Base.few_targets (ha : Base Z D e t u a) (hf : Flat I W q)
    (hw : W.Nonempty) (hi : i ∈ I) (hs : Tolls K h M D.card p a t q)
    (ht : 0 < t) (hh : 0 < h) (hn : p^K ≤ 4*h) :
    ((Lift.impliesZero (letters D Z e) I W i).card:ℝ) <
      (2*↑(3*K:ℕ)+1)*(1/(t:ℝ)*h) := by
  let Y := letters D Z e
  have hex : ∀ v : Fin h, ∃ p : Fin m × Fin h, v ∈ Lift.impliesZero Y I W i →
      p.1 ∈ I ∧ p ≠ (i,v) ∧ ∀ w ∈ W, v ∈ Y (w i) → knows Y w p := by
    intro v
    by_cases hv : v ∈ Lift.impliesZero Y I W i
    · obtain ⟨p,hp⟩ := (mem_filter.mp hv).2
      exact ⟨p,fun _ => hp⟩
    exact ⟨(i,v),fun h => (hv h).elim⟩
  choose f h using hex
  have hq : Queries Y I W i (Lift.impliesZero Y I W i) f :=
    ⟨fun v hv => (h v hv).1,fun v hv => (h v hv).2.1,fun v hv => (h v hv).2.2⟩
  exact ha.sparse_queries hf hw hi hs ht hh hn hq

end
end Flagship.Folded
