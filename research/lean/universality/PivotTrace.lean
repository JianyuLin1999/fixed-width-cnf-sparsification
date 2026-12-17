import PivotImages

/-!
# Counting restrictions of a set of assignments
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

variable {R : Finset (Fin n → Fin m)} {z₀ t₀ : Fin m}

def cutMap (z : Fin m) (S : Finset (Fin n)) (f : Fin n → Fin m) (x : Fin n) :=
  if x ∈ S then f x else z

def traces (z : Fin m) (S : Finset (Fin n)) (R : Finset (Fin n → Fin m)) :=
  R.image (cutMap z S)

@[simp] theorem cut_at (hv : v ∈ S) (z : Fin m) (f : Fin n → Fin m) :
    cutMap z S f v = f v := if_pos hv

theorem cut_agree (h : ∀ x ∈ S, f x = g x) (z : Fin m) :
    cutMap z S f = cutMap z S g := by
  funext x
  by_cases hx : x ∈ S <;> simp [cutMap,hx,show x ∈ S → f x = g x from h x]

theorem traces_single (z : Fin m) (v : Fin n) (R : Finset (Fin n → Fin m)) :
    (traces z {v} R).card ≤ m := by
  refine le_trans (b:= (univ : Finset (Fin m)).card) ?_ (by simp)
  apply card_le_card_of_injOn (fun f => f v) (fun f _ => mem_univ _)
  intro f hf g hg he
  obtain ⟨f,_,rfl⟩ := mem_image.mp hf
  obtain ⟨g,_,rfl⟩ := mem_image.mp hg
  simp [cutMap] at he
  apply cut_agree
  simpa using he

theorem traces_pinned (z : Fin m) (hv : ∀ f ∈ R, f v = t₀) :
    (traces z {v} R).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro f hf g hg
  obtain ⟨f,hF,rfl⟩ := mem_image.mp hf
  obtain ⟨g,hG,rfl⟩ := mem_image.mp hg
  apply cut_agree
  simpa using (hv f hF).trans (hv g hG).symm

theorem trace_union (z : Fin m) (S T : Finset (Fin n)) (R : Finset (Fin n → Fin m)) :
    (traces z (S ∪ T) R).card ≤ (traces z S R).card * (traces z T R).card := by
  rw [←card_product]
  let h := fun u : Fin n → Fin m => (cutMap z S u,cutMap z T u)
  have restr {U : Finset (Fin n)} (hs : U ⊆ S ∪ T) (f : Fin n → Fin m) :
      cutMap z U (cutMap z (S ∪ T) f) = cutMap z U f :=
    cut_agree (fun x hx => cut_at (hs hx) _ _) _
  apply card_le_card_of_injOn h
  · intro f hf
    obtain ⟨f,hF,rfl⟩ := mem_image.mp hf
    refine mem_product.mpr ⟨mem_image.mpr ⟨f,hF,?_⟩,mem_image.mpr ⟨f,hF,?_⟩⟩
    · exact (restr subset_union_left _).symm
    exact (restr subset_union_right _).symm
  intro f hf g hg he
  obtain ⟨f,_,rfl⟩ := mem_image.mp hf
  obtain ⟨g,_,rfl⟩ := mem_image.mp hg
  simp only [h, Prod.mk.injEq,restr subset_union_left,restr subset_union_right] at he
  refine cut_agree (fun x hx => ?_) _
  rcases mem_union.mp hx with hx|hx
  · simpa [hx] using congrFun he.1 x
  simpa [hx] using congrFun he.2 x

end
end Flagship.Containers.Routing.Universality.Pivot
