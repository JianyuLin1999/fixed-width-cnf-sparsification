import TreeSections

/-!
# From the semantic witnesses to integral covers of the given hypergraph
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
theorem semantic_cover (hr : Based H W) (hg : Based G U) (hq : 0 ≤ q)
    (he : ∀ X ⊆ W, Legal G X → Legal H X) :
    ∃ A, Covers A H ∧ bill q A ≤ bill q G := by
  let A := G.filter (fun F => ∃ E ∈ H, F ⊆ E)
  refine ⟨A,⟨?_,?_⟩,?_⟩
  · intro E hm
    have hh : ¬ Legal G E := fun hl => he E (hr _ hm).2 hl E hm Subset.rfl
    unfold Legal at hh
    push Not at hh
    obtain ⟨F,hf,hs⟩ := hh
    exact ⟨F,mem_filter.mpr ⟨hf,E,hm,hs⟩,hs⟩
  · intro F hf
    have hv := mem_filter.mp hf
    exact ⟨(hg _ hv.1).1,hv.2⟩
  rw [bill_sum,bill_sum]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

omit [DecidableEq V] in
theorem tree_outcome (h : TreePrice P U W r q a) (hr : Based H W)
    (he : ∀ X ⊆ W, Legal H X ↔ P X) (hr' : 0 < r) (ha : 0 ≤ a) (hq : 0 < q) :
    ∃ G, Covers G H ∧ rateCurve r (a/q) * bill q G ≤ loss (odds a) H W := by
  obtain ⟨B,hb,hl,hc⟩ := h
  obtain ⟨G,hg,hu⟩ := semantic_cover hr hb hq.le
    (fun X hx hX => (he X hx).mpr (hl X hx hX))
  have hh : law W a (okay H) = accept W a P := accept_iff he a
  rw [←hh] at hc
  obtain ⟨hp,hlog⟩ := log_okay (fun E h => (hr E h).1) ha W
  have hx := (Real.log_le_iff_le_exp hp).mpr hc
  rw [hlog,neg_le_neg_iff] at hx
  exact ⟨G,hg,(mul_le_mul_of_nonneg_left hu (rate_nn hr' (by positivity))).trans hx⟩

def TreeModel (H : Graph V) (W : Finset V) (r : ℕ) : Prop :=
  ∃ (P : Finset V → Prop) (U : Finset V) (k : ℕ), ReadTree P U k ∧ k ≤ r ∧
    ∀ X ⊆ W, Legal H X ↔ P X

theorem tree_comparison (h : TreeModel H W r) (hr : Based H W)
    (ha : 0 ≤ a) (hq : 0 < q) :
    ∃ G, Covers G H ∧ rateCurve r (a/q) * bill q G ≤ loss (odds a) H W := by
  obtain ⟨P,U,k,hP,hk,he⟩ := h
  have hw := hP.sections hP.start ha hq W
  have hh : TreePrice P U W r q a :=
    hw.weaken Subset.rfl (fun _ _ => by simp) hP.bound hk ha hq.le
  exact tree_outcome hh hr he (hP.bound.trans_le hk) ha hq



end
end Flagship.Containers.Routing
