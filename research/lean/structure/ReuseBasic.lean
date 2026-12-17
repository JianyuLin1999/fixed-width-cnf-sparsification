import ReuseLaw

/-!
# The one-input event and the conjunction of acceptances
-/
namespace Flagship.Containers.Routing.Reused
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V R : Type*} [DecidableEq V] [DecidableEq R]
variable {P Q : Finset V → Prop} {W U X Y Z S E F T I J D : Finset V} {H A G B : Graph V}
variable {q p x y z t a b c d e h w δ : ℝ} {m k n i l r j : ℕ}

theorem one (v : V) (hv : v ∈ W) (hq : 0 < q) (hs : Scale b t 1) :
    Record (fun X => v ∉ X) {v} W q b t 1 (4*b*q) := by
  have hb : 0 < b := by linarith [hs.pos]
  have ht := hs.time
  refine ⟨by positivity,⟨{{v}},?_,?_,?_⟩,?_,?_⟩
  · intro F hf
    rw [mem_singleton.mp hf]
    exact ⟨singleton_nonempty _,Subset.rfl⟩
  · exact fun Y _ hl hv => hl {v} (mem_singleton_self _) (singleton_subset_iff.mpr hv)
  · simp [bill_sum]
  · have h₁ : accept (W.erase v) (4*b*q*t) (fun X => v ∉ X) = 1 := by
      apply accept_eq
      intro X hx
      exact if_pos (fun h => notMem_erase v W (hx h))
    have h₂ : accept (W.erase v) (4*b*q*t) (fun X => v ∉ insert v X) = 0 := by
      apply accept_eq
      intro X _
      exact if_neg (by simp)
    conv_lhs => rw [←insert_erase hv,accept_insert (notMem_erase _ _),h₁,h₂]
    rw [chance,rate_leaf]
    apply le_of_eq
    ring_nf
  · refine ⟨fun _ => Real.exp (-(slope t 1*(4*b*q))),fun _ _ _ => rfl,?_,(law_const _ _ _).le⟩
    intro X _
    have hc : CardOK (fun X => v ∉ X) {v} W {v} ∅ :=
      ⟨Subset.rfl,fun _ h => by simp at h,fun _ _ hd _ => disjoint_singleton_right.mp hd⟩
    have h₀ := alone (q:=q) (b:=b) (t:=t) (X:=X) hc
      (fun _ _ hh => disjoint_singleton_right.mpr (fun hv => hh (mem_union_right _ hv)))
    apply h₀.relax
    rw [tag,Real.exp_le_exp]
    simp [bill_none,slope]
    linarith

theorem Record.up {l : ℕ} (h : Record P U W q b t i x)
    (hi : 0 < i) (hj : i ≤ l) (ht : 0 ≤ t) :
    Record P U W q b t l x :=
  ⟨h.1,h.2.1,
    h.2.2.1.trans (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (rate_anti hi hj ht) h.1))),
    h.2.2.2.mono (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (slope_mono hi hj t) h.1)))⟩

theorem Record.both (hp : Record P U W q b t i x) (hh : Record Q T W q b t j y)
    (hi : 0 < i) (hj : 0 < j) (hd : Disjoint U T) (hu : Off U P) (ht : Off T Q)
    (hq : 0 < q) (hs : Scale b t (max i j)) :
    Record (fun X => P X ∧ Q X) (U ∪ T) W q b t (max i j) (x+y) := by
  have hb : 0 < b := by linarith [hs.pos]
  have ha := hs.time
  obtain ⟨hx,⟨A,hA,hf,hv⟩,h₁,f,hL,hL',hc⟩ := hp.up hi (le_max_left i j) ha.le
  obtain ⟨hy,⟨B,hB,hg,hw⟩,h₂,g,hK,hK',hd'⟩ := hh.up hj (le_max_right i j) ha.le
  refine ⟨by positivity,⟨A ∪ B,union_based hA hB,?_,?_⟩,?_,?_⟩
  · intro X hX he
    exact ⟨hf X hX (fun E hm => he E (mem_union_left _ hm)),
      hg X hX (fun E hm => he E (mem_union_right _ hm))⟩
  · exact (subadd (q:=fun _ => 4*b*q) (fun _ => by positivity) A B).trans (add_le_add hv hw)
  · rw [off_mul hd hu ht,mul_add,neg_add,Real.exp_add]
    exact mul_le_mul h₁ h₂ (accept_nonneg (by positivity) W Q) (Real.exp_pos _).le
  · refine ⟨fun X => f X*g X,hL.mul hK,
      fun X hX => (hL' X hX).combine (hK' X hX) hd hq.le ha.le,?_⟩
    have h₃ : 0 ≤ law W (4*b*q*t) g := by
      rw [←law_const W (4*b*q*t) 0]
      exact law_mono (by positivity) (fun X hX => (hK' X hX).nn)
    rw [on_product hd hL hK,mul_add,neg_add,Real.exp_add]
    exact mul_le_mul hc hd' h₃ (Real.exp_pos _).le

end
end Flagship.Containers.Routing.Reused
