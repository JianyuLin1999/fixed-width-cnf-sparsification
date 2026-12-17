import ReuseArcs

/-!
# An injective witness for every edge, including after folding
-/
namespace Flagship.Containers.Routing.Reused.Hierarchy
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V R : Type*} [DecidableEq V] [DecidableEq R]
variable {P Q : Finset V → Prop} {W U X Y Z S E F T I J D : Finset V} {H A G B : Graph V}
variable {q p x y z t a b c d e h w δ : ℝ} {m k n i l r j : ℕ}
variable {C : Finset V} {N : Graph R} {π : V → R} {v u : V} {d : ℕ}

variable {g : R → Fin d → R} {u₀ v₀ : R} {c₀ : Fin (d+1)} {Z₀ : Finset (Occ R k m d)}

def slot (u : R) (i : Fin d) (v : Site R k m) : Fin (d+1) :=
  if v.1.1 = u then 0 else i.succ

theorem room (E : Finset (Site R k m)) (s : Site R k m → Fin (d+1)) :
    copy E s ⊆ sheet (d+1) E ∧ Set.InjOn Prod.fst (↑(copy E s) : Set (Occ R k m d)) := by
  refine ⟨below.mpr ((downstairs_copy s E).subset),?_⟩
  intro x hx y hy he
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  obtain ⟨v,_,rfl⟩ := mem_image.mp hy
  change u = v at he
  rw [he]

theorem fires (E : Finset (Site R k m)) (s : Site R k m → Fin (d+1))
    (u : R) (c : Fin (d+1)) (hh : onSite E u)
    (hv : ∀ z : Site R k m, z.1.1 = u → s z = c) :
    ¬ dark u c (copy E s) := by
  rintro ⟨i,hi⟩
  obtain ⟨⟨v,j⟩,hj,he⟩ := mem_image.mp (one_on.mp hh i)
  change v = (u,i) at he
  subst v
  exact hi j (mem_image.mpr ⟨_,hj,Prod.ext rfl (hv _ rfl)⟩)

theorem awake (E : Finset (Site R k m)) (u : R) (c : Fin (d+1))
    (hh : ¬ dark u c (sheet (d+1) E)) : onSite E u := by
  unfold dark at hh
  push Not at hh
  refine one_on.mpr fun i => ?_
  obtain ⟨j,hj⟩ := hh i
  exact mem_image.mpr ⟨_,(mem_product.mp hj).1,rfl⟩

variable [Fintype R]

theorem simple (hf : ∀ u i, u ≠ g u i) (k m : ℕ) :
    Simple (family (arcs g) k m) (accepts g) := by
  intro E he
  obtain ⟨F,hF,h⟩ := mem_biUnion.mp he
  obtain ⟨z,_,rfl⟩ := mem_image.mp h
  obtain ⟨D,hD,rfl⟩ := mem_image.mp hF
  obtain ⟨⟨u,i⟩,_,rfl⟩ := mem_image.mp hD
  let A := copy (sheet k (edge g (u,i))) z
  have h₀ : sheet k (edge g (u,i)) ⊆ downstairs A := (downstairs_copy z _).symm.subset
  have hu := every_on.mp h₀ u (by simp [edge])
  have hv := every_on.mp h₀ (g u i) (by simp [edge])
  obtain ⟨ha,hb⟩ := room A (slot u i)
  refine ⟨_,ha,hb,?_⟩
  intro hh
  rcases hh u with h₁|h₂
  · exact fires A (slot u i) u 0 hu (by intro x hx; simp [slot,hx]) h₁
  exact fires A (slot u i) (g u i) i.succ hv
    (by intro x hx; simp [slot,hx,(hf u i).symm]) (h₂ i)

theorem preserves (hm : 0 < m) (X : Finset (Site R k m))
    (h : Legal (family (arcs g) k m) X) :
    accepts g (sheet (d+1) X) := by
  intro u
  by_cases hu : dark u (0 : Fin (d+1)) (sheet (d+1) X)
  · exact .inl hu
  refine .inr ?_
  intro i
  by_contra hi
  apply (lit hm).mpr _ h
  refine ⟨_,arc_in g u i,?_⟩
  simpa using And.intro (awake X _ _ hu) (awake X _ _ hi)

theorem upper [Nonempty R] (h : ∀ i, Injective (fun u => g u i))
    (hf : ∀ u i, u ≠ g u i) (hd : 0 < d) (hk : 0 < k) (hm : 0 < m) :
    Model (family (arcs g) k m) univ (d+1) (2*k) :=
  ⟨_,_,_,whole h hd hk hm,le_rfl,by simp [sheet],simple hf k m,
    fun X _ => preserves hm X⟩

end
end Flagship.Containers.Routing.Reused.Hierarchy
