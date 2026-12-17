import AxisLetter

/-!
# Edges on one coordinate and recognition of the varying coordinate
-/
namespace Flagship.Containers.Routing.Cross.Axis
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {B I : Type} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
variable {a b c : B} {i j : I} {q u : ℝ} {k r m n : ℕ}
variable {x y z w : Board I B} {S E F G : Finset (Board I B)} {A : Graph (Board I B)}


def edge (x : Board I B) (i : I) (a : B) : Finset (Board I B) :=
  (tile a).image (update x i)

theorem edge_card (x : Board I B) (i : I) (a : B) :
    (edge x i a).card = 2*(Fintype.card B - 1) := by
  rw [edge,card_image_of_injective _ (update_injective ..),tile_card]

theorem edge_mem : y ∈ edge x i a ↔ (∀ j, j ≠ i → y j = x j) ∧ a ∈ labels (y i) := by
  constructor
  · intro h
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    exact ⟨fun j hj => update_of_ne hj _ _,by rw [update_self]; exact (mem_filter.mp hs).2⟩
  · rintro ⟨h,ha⟩
    refine mem_image.mpr ⟨y i,mem_filter.mpr ⟨mem_univ _,ha⟩,?_⟩
    ext j : 1
    by_cases hj : j = i
    · subst j; rw [update_self]
    · exact (update_of_ne hj _ _).trans (h j hj).symm

theorem center (hy : y ∈ edge x i a) (b : B) : edge x i b = edge y i b := by
  ext z
  have h := (edge_mem.mp hy).1
  simp only [edge_mem]
  exact and_congr_left' ⟨fun g j hj => (g j hj).trans (h j hj).symm,
    fun g j hj => (g j hj).trans (h j hj)⟩

theorem shared_coord (h : 1 < (edge x i a ∩ edge y j b).card) : i = j := by
  obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp h
  by_contra hn
  refine hne (funext fun l => ?_)
  by_cases hl : l = i
  · have h₁ := (edge_mem.mp (mem_inter.mp hu).2).1 l (hl ▸ hn)
    have h₂ := (edge_mem.mp (mem_inter.mp hv).2).1 l (hl ▸ hn)
    exact h₁.trans h₂.symm
  · have h₁ := (edge_mem.mp (mem_inter.mp hu).1).1 l hl
    have h₂ := (edge_mem.mp (mem_inter.mp hv).1).1 l hl
    exact h₁.trans h₂.symm

theorem from_symbol (h : a ≠ b) (x : Board I B) (i : I) :
    update x i (symbol h) ∈ edge x i a ∩ edge x i b := by
  have he : ∀ j, j ≠ i → (update x i (symbol h)) j = x j := fun j hj => update_of_ne hj _ _
  exact mem_inter.mpr ⟨edge_mem.mpr ⟨he,by simp [fixed]⟩,edge_mem.mpr ⟨he,by simp [fixed]⟩⟩

theorem overlap (h : a ≠ b) (x : Board I B) (i : I) :
    edge x i a ∩ edge x i b = {update x i (symbol h),update x i (flip (symbol h))} := by
  ext y
  constructor
  · intro hy
    obtain ⟨⟨u,hm,hu⟩,hb⟩ := (and_congr_left' mem_image).mp (mem_inter.mp hy)
    subst y
    have hb' := (edge_mem.mp hb).2
    rw [update_self] at hb'
    rcases either_way h (mem_filter.mp hm).2 hb' with he|he <;> simp [he]
  · intro hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact from_symbol h x i
    · have he : ∀ j, j ≠ i → (update x i (flip (symbol h))) j = x j :=
        fun j hj => update_of_ne hj _ _
      exact mem_inter.mpr ⟨edge_mem.mpr ⟨he,by simp [turns,fixed]⟩,
        edge_mem.mpr ⟨he,by simp [turns,fixed]⟩⟩

theorem overlap_card (h : a ≠ b) (x : Board I B) (i : I) :
    (edge x i a ∩ edge x i b).card = 2 := by
  rw [overlap h]
  exact card_pair (fun he => flip_diff _ (update_injective x i he.symm))

end
end Flagship.Containers.Routing.Cross.Axis
