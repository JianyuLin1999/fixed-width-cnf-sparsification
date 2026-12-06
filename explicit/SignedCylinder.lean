import SignedTests
/-! Extending fixed points to k distinct columns gives an injection of the
cylinder into a free table of k-d values.  Colliding columns have empty cylinder. -/
namespace ExplicitCNF.Signed
open Finset
open scoped Classical
variable {X F : Type*} [Fintype X] [Fintype F] [DecidableEq X] [DecidableEq F]

theorem graph_cylinder_bound {k : ℕ} (ks : k≤Fintype.card X)
    (g : (Fin k → F) → Finset (X × F)) (v : (Fin k → F) → X → F)
    (memg : ∀ f x y, (x,y) ∈ g f ↔ v f x=y)
    (unique : ∀ {f f' : Fin k → F} {E : Finset (X × F)},
      k≤E.card → E⊆g f → E⊆g f' → f=f')
    (E : Finset (X × F)) (d : E.card≤k) :
    (cyl (univ.image g) E).card ≤ (Fintype.card F)^(k-E.card) := by
  classical
  let U := cyl (univ.image g) E
  by_cases non : U.Nonempty
  · obtain ⟨Z,hZ⟩ := non
    obtain ⟨iz,ez⟩ := mem_filter.mp hZ
    obtain ⟨f,_,rf⟩ := mem_image.mp iz
    have inj : Set.InjOn Prod.fst (↑E : Set (X × F)) := by
      rintro ⟨x,y⟩ hy ⟨x',y'⟩ hy' eq
      change x=x' at eq
      subst x'
      have h0 := (memg f x y).1 (rf ▸ ez hy)
      have h1 := (memg f x y').1 (rf ▸ ez hy')
      congr 1
      exact h0.symm.trans h1
    let D := E.image Prod.fst
    have dD : D.card=E.card := card_image_of_injOn inj
    obtain ⟨T,hDT,_,size⟩ := exists_subsuperset_card_eq (subset_univ D) (dD ▸ d) (by simpa using ks)
    let J := T \ D
    have jsize : J.card=k-E.card := by simp only [J,card_sdiff_of_subset hDT,size,dD]
    have every (z : ↥U) : ∃ f, g f=z.1 := by
      obtain ⟨f,_,h⟩ := mem_image.mp (mem_filter.mp z.2).1
      exact ⟨f,h⟩
    choose rep hrep using every
    let lookup : ↥U → (↥J → F) := fun z i => v (rep z) i.1
    have inj' : Function.Injective lookup := by
      intro z z' same
      have part (x) (hx : x∈T) : v (rep z) x=v (rep z') x := by
        by_cases hd : x∈D
        · obtain ⟨⟨x',y⟩,mem,eq⟩ := mem_image.mp hd
          change x'=x at eq
          subst x'
          exact ((memg (rep z) x y).1 (hrep z ▸ (mem_filter.mp z.2).2 mem)).trans
            ((memg (rep z') x y).1 (hrep z' ▸ (mem_filter.mp z'.2).2 mem)).symm
        · exact congrFun same (⟨x, mem_sdiff.mpr ⟨hx,hd⟩⟩ : ↥J)
      let C := T.image (fun x => (x,v (rep z) x))
      have cs : C.card=k := (card_image_of_injective _ (fun x y e=>congrArg Prod.fst e)).trans size
      have one : C⊆g (rep z) := by
        intro a ha
        obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
        exact (memg _ _ _).2 rfl
      have two : C⊆g (rep z') := by
        intro a ha
        obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
        exact (memg _ _ _).2 (part x hx).symm
      have eq := unique (le_of_eq cs.symm) one two
      apply Subtype.ext
      exact (hrep z).symm.trans ((congrArg g eq).trans (hrep z'))
    have c := Fintype.card_le_of_injective lookup inj'
    simpa [U,jsize] using c
  · change U.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp non]
    simp
#print axioms graph_cylinder_bound
end ExplicitCNF.Signed
