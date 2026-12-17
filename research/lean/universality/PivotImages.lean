import PivotRadius

/-!
# Anchors and image constraints on separated vertices
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

def respects (C : Host n) (J : Host m) (f : Fin n → Fin m) : Prop :=
  ∀ E ∈ C, E.image f ∈ J

theorem respects.mono (h : respects C J f) (ha : A ⊆ C) : respects A J f :=
  fun E he => h E (ha he)

theorem respects.step (h : respects C J f) (hy : w' ∈ stepSet C v) :
    f w' ∈ stepSet J (f v) := by
  rcases mem_step.mp hy with rfl|⟨E,he,hv,hw⟩
  · exact mem_step.mpr (.inl rfl)
  exact mem_step.mpr (.inr ⟨_,h E he,mem_image_of_mem _ hv,mem_image_of_mem _ hw⟩)

theorem respects.ball (h : respects C J f) (hy : w' ∈ reach C v D) :
    f w' ∈ reach J (f v) D := by
  induction D generalizing w' with
  | zero =>
    simp only [reach,mem_singleton] at hy
    rw [hy];exact self_reach ..
  | succ D ih =>
    rw [reach] at hy ⊢
    obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hy
    exact mem_biUnion.mpr ⟨_,ih hx,h.step hy⟩

theorem sub_sep (hs : separated C P D) (ha : A ⊆ C) :
    separated A (P ∩ vertices A) D := by
  have h : respects A C id := by simpa [respects] using show ∀ E ∈ A, E ∈ C from fun _ he => ha he
  intro x hx y hy hxy
  exact hs _ (mem_inter.mp hx).1 _ (mem_inter.mp hy).1 (h.ball hxy)

theorem Parts.anchors (hc : Parts C k) (hs : separated C P D) (hp : P ⊆ vertices C) :
    D * P.card ≤ D*k + (vertices C).card := by
  induction hc generalizing P with
  | one h => simpa using whole_sep h hs hp
  | @join A B i j _ _ hd ih ij =>
    have ha := ih (sub_sep hs (show A ⊆ A ∪ B from subset_union_left)) inter_subset_right
    have hb := ij (sub_sep hs (show B ⊆ A ∪ B from subset_union_right)) inter_subset_right
    have he : P.card = (P ∩ vertices A).card + (P ∩ vertices B).card := by
      rw [union_vertices] at hp
      rw [←card_union_of_disjoint (hd.mono inter_subset_right inter_subset_right),
        ← inter_union_distrib_left,inter_eq_left.mpr hp]
    rw [he,mul_add,mul_add,union_vertices,card_union_of_disjoint hd]
    omega

end
end Flagship.Containers.Routing.Universality.Pivot
