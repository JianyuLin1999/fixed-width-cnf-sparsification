import CloneSections

/-!
# Product identities for disjoint blocks of coordinates
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


variable {m : ℕ} {D Z : Finset (V × Fin m)} {J : Graph (V × Fin m)}

theorem split_cube (h : Disjoint W U) (f : Finset V → ℝ) :
    ∑ Y ∈ (W ∪ U).powerset, f Y =
      ∑ S ∈ W.powerset, ∑ E ∈ U.powerset, f (S ∪ E) := by
  rw [←sum_product _ _ (fun w => f (w.1 ∪ w.2))]
  symm
  apply sum_bij' (fun X _ => X.1 ∪ X.2) (fun Y _ => (Y \ U,Y ∩ U))
  · intro X hx
    exact mem_powerset.mpr (union_subset_union
      (mem_powerset.mp (mem_product.mp hx).1) (mem_powerset.mp (mem_product.mp hx).2))
  · intro Y hy
    refine mem_product.mpr ⟨mem_powerset.mpr ?_,mem_powerset.mpr inter_subset_right⟩
    intro v hv
    exact (mem_union.mp (mem_powerset.mp hy (mem_sdiff.mp hv).1)).resolve_right (mem_sdiff.mp hv).2
  · intro X hx
    have ha := mem_powerset.mp (mem_product.mp hx).1
    have hb := mem_powerset.mp (mem_product.mp hx).2
    have hc : Disjoint X.1 U := h.mono_left ha
    apply Prod.ext
    · ext v
      simp only [mem_sdiff,mem_union]
      exact ⟨fun hv => hv.1.resolve_right (fun h' => hv.2 (hb h')),
        fun hv => ⟨Or.inl hv,disjoint_left.mp hc hv⟩⟩
    · ext v
      simp only [mem_inter,mem_union]
      exact ⟨fun hv => hv.1.resolve_left (fun h' => disjoint_left.mp hc h' hv.2),
        fun hv => ⟨Or.inr hv,hb hv⟩⟩
  · intro Y _
    exact sdiff_union_inter Y U
  · intro X _
    rfl

omit [DecidableEq V] in
theorem cube_eval (W : Finset V) (t : ℝ) :
    ∑ Y ∈ W.powerset, t^Y.card = (1+t)^W.card := by
  simpa only [prod_const] using (prod_one_add (f := fun _ => t) W).symm

theorem down_row (h : Z ⊆ {v} ×ˢ (univ : Finset (Fin m))) (hne : Z ≠ ∅) :
    downstairs Z = {v} := by
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr hne
  have hf : ∀ z ∈ Z, z.1 = v := fun _ hz => mem_singleton.mp (mem_product.mp (h hz)).1
  ext w
  rw [downstairs,mem_image,mem_singleton]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact hf z hz
  · rintro rfl
    exact ⟨a,ha,hf a ha⟩

theorem sum_row (D : Finset (V × Fin m)) (v : V) (t : ℝ) (f : Finset V → ℝ) :
    (∑ Z ∈ ({v} ×ˢ (univ : Finset (Fin m))).powerset,
      t^Z.card * f (downstairs (D ∪ Z))) =
        f (downstairs D) + ((1+t)^m-1) * f (insert v (downstairs D)) := by
  let R := {v} ×ˢ (univ : Finset (Fin m))
  have hc : R.card = m := by simp [R]
  calc
    _ = ∑ Z ∈ R.powerset, (t^Z.card * f (insert v (downstairs D)) +
        if Z = ∅ then f (downstairs D) - f (insert v (downstairs D)) else 0) := by
      apply sum_congr rfl
      intro Z hz
      by_cases he : Z = ∅
      · rw [he,if_pos rfl,union_empty,card_empty,pow_zero,one_mul,one_mul]
        ring
      · rw [if_neg he,add_zero]
        have h : downstairs (D ∪ Z) = insert v (downstairs D) := by
          change (D ∪ Z).image Prod.fst = _
          rw [image_union]
          change downstairs D ∪ downstairs Z = _
          rw [down_row (mem_powerset.mp hz) he,union_singleton]
        rw [h]
    _ = _ := by
      rw [sum_add_distrib,←sum_mul,cube_eval,hc,sum_ite_eq',
        if_pos (mem_powerset.mpr (empty_subset _))]
      ring

end
end Flagship.Containers.Routing
