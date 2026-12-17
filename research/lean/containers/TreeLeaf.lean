import TreeInputs

/-!
# Prices of a free input and of a branch without a possible failure
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

omit [DecidableEq V] in
theorem accept_eq {z : ℝ} (hx : ∀ X ⊆ W, testFn P X = z) (a : ℝ) :
    accept W a P = z := (law_congr (g:=fun _ => z) hx a).trans (law_const W a z)

omit [DecidableEq V] in
theorem accept_nonneg (ha : 0 ≤ a) (W : Finset V) (P : Finset V → Prop) :
    0 ≤ accept W a P := by
  rw [←law_const W a 0]
  apply law_mono ha
  intro X _
  unfold testFn
  split <;> norm_num

omit [DecidableEq V] in
theorem accept_iff (he : ∀ X ⊆ W, P X ↔ Q X) (a : ℝ) :
    accept W a P = accept W a Q := by
  apply law_congr
  intro X hX
  simp only [testFn,he X hX]

omit [DecidableEq V] in
theorem tree_vacant (he : ∀ X ⊆ W, P X) :
    TreePrice P U W r q a := by
  refine ⟨∅,fun _ h => by simp at h,fun X hx _ => he X hx,?_⟩
  have hh : ∀ X ⊆ W, testFn P X = 1 := fun X hx => if_pos (he X hx)
  simp [accept_eq hh a,bill_none]

theorem tree_leaf (hv : v ∉ S) (hq : 0 < q) :
    TreePrice (fun X => v ∉ S ∪ X) {v} W 1 q a := by
  by_cases hw : v ∈ W
  case neg =>
    exact tree_vacant fun X hx h => (mem_union.mp h).elim hv (fun t => hw (hx t))
  refine ⟨{{v}},?_,?_,?_⟩
  · intro E he
    rw [mem_singleton.mp he]
    exact ⟨singleton_nonempty _,Subset.rfl⟩
  · intro X _ hl h
    exact hl {v} (mem_singleton_self _) (singleton_subset_iff.mpr ((mem_union.mp h).resolve_left hv))
  have h₁ : accept (W.erase v) a (fun X => v ∉ S ∪ X) = 1 := by
    apply accept_eq
    intro X hx
    exact if_pos (fun h => notMem_erase v W (hx ((mem_union.mp h).resolve_left hv)))
  have h₂ : accept (W.erase v) a (fun X => v ∉ S ∪ insert v X) = 0 := by
    apply accept_eq
    intro X _
    exact if_neg (by simp)
  conv_lhs => rw [←insert_erase hw,accept_insert (notMem_erase _ _),h₁,h₂]
  simp [bill_sum,rate_leaf,div_mul_cancel₀ a hq.ne',chance]

omit [DecidableEq V] in
theorem TreePrice.weaken (h : TreePrice P U W r q a) (ht : U ⊆ T)
    (he : ∀ X ⊆ W, P X ↔ Q X) (hr : 0 < r) (hk : r ≤ k) (ha : 0 ≤ a)
    (hq : 0 ≤ q) : TreePrice Q T W k q a := by
  obtain ⟨G,hb,hl,hg⟩ := h
  exact ⟨G,fun E he => ⟨(hb E he).1,(hb E he).2.trans ht⟩,
    fun X hx hh => (he X hx).mp (hl X hx hh),
    (accept_iff he a).ge.trans (hg.trans (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (rate_anti hr hk (by positivity))
        (bill_pos hq G)))))⟩



end
end Flagship.Containers.Routing
