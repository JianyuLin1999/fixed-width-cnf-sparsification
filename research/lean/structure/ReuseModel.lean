import ReuseInduction
import CloneLoss

/-!
# Repeated variables and triggers using at most one occurrence per variable
-/
namespace Flagship.Containers.Routing.Reused
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V R : Type*} [DecidableEq V] [DecidableEq R]
variable {P Q : Finset V → Prop} {W U X Y Z S E F T I J D : Finset V} {H A G B : Graph V}
variable {q p x y z t a b c d e h w δ : ℝ} {m k n i l r j : ℕ}

def sheet (m : ℕ) (W : Finset V) : Finset (V × Fin m) := W ×ˢ univ
variable {L : Finset (V × Fin m) → Prop}
variable {O M K D₀ : Finset (V × Fin m)} {J₀ : Graph (V × Fin m)}

def Simple (H : Graph V) (L : Finset (V × Fin m) → Prop) : Prop :=
  ∀ E ∈ H, ∃ D ⊆ sheet m E, Set.InjOn Prod.fst (↑D : Set (V × Fin m)) ∧ ¬ L D

/-- Each edge has at least one witness with no repeated variable.
Other witnesses are allowed. The rank bound is on the unfolded tree. -/
def Model (H : Graph V) (W : Finset V) (m r : ℕ) : Prop :=
  ∃ (L : Finset (V × Fin m) → Prop) (O : Finset (V × Fin m)) (k : ℕ),
    ReadTree L O k ∧ k ≤ r ∧ O ⊆ sheet m W ∧ Simple H L ∧
    ∀ X ⊆ W, Legal H X → L (sheet m X)

omit [DecidableEq V] in
theorem up (h : X ⊆ Y) (m : ℕ) : sheet m X ⊆ sheet m Y :=
  product_subset_product h Subset.rfl

theorem sheets (m : ℕ) (X Y : Finset V) :
    sheet m (X ∪ Y) = sheet m X ∪ sheet m Y := union_product

theorem below : K ⊆ sheet m W ↔ downstairs K ⊆ W :=
  ⟨fun h _ hy => by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (mem_product.mp (h hx)).1,
   fun h _ hx => mem_product.mpr ⟨h (mem_image_of_mem _ hx),mem_univ _⟩⟩

theorem miss_iff : Disjoint (sheet m Y) K ↔ Disjoint Y (downstairs K) := by
  rw [disjoint_left,disjoint_left]
  constructor
  · intro h v hv h'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h'
    exact h (mem_product.mpr ⟨hv,mem_univ _⟩) hx
  · exact fun h _ hv h' => h (mem_product.mp hv).1 (mem_image_of_mem _ h')

theorem row_size (K : Finset (V × Fin m)) :
    K.card ≤ (downstairs K).card*m := by
  have hh : K ⊆ sheet m (downstairs K) := below.mpr Subset.rfl
  simpa [sheet] using card_le_card hh

theorem real_law (W : Finset V) (m : ℕ) (t : ℝ) (f : Finset V → ℝ) :
    law (sheet m W) t (fun X => f (downstairs X)) = law W ((m:ℝ)*t) f := by
  unfold sheet law op
  rw [collapse W m (odds t) f,card_product,card_univ,Fintype.card_fin,odds,odds,
    show 1+(Real.exp t - 1) = Real.exp t by ring,Real.exp_nat_mul,mul_comm W.card,pow_mul]

def extract (G : Graph (V × Fin m)) : Graph V :=
  (G.filter (fun F : Finset (V × Fin m) => Set.InjOn Prod.fst (↑F : Set (V × Fin m)))).image downstairs

theorem extract_cost (G : Graph (V × Fin m)) (hq : 0 ≤ q) : bill q (extract G) ≤ bill q G := by
  let A := G.filter (fun F : Finset (V × Fin m) => Set.InjOn Prod.fst (↑F : Set (V × Fin m)))
  rw [bill_sum,bill_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun F => q^F.card)
    (show A ⊆ G from filter_subset _ _) (fun _ _ _ => by positivity))
  have h₁ : ∀ F ∈ A, downstairs F ∈ extract G := fun F hf => mem_image_of_mem _ hf
  rw [←sum_fiberwise_of_maps_to h₁ (fun F => q ^ F.card)]
  apply sum_le_sum
  intro E he
  obtain ⟨F,hf,rfl⟩ := mem_image.mp he
  have h₃ : (downstairs F).card = F.card := card_image_iff.mpr (mem_filter.mp hf).2
  rw [h₃]
  exact single_le_sum (f:=fun J => q^J.card) (fun _ _ => by positivity)
    (show F ∈ A.filter (fun i => downstairs i = downstairs F) from mem_filter.mpr ⟨hf,rfl⟩)

end
end Flagship.Containers.Routing.Reused
