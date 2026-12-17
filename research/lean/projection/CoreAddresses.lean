import MissCost

/-!
# A physical positive core identifies both its row and all its logical coordinates
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
open Robust.Design
variable {l : ℕ}

variable [Fintype I] [DecidableEq I]


theorem core_inj : Function.Injective (coreSet (w:=w) (l:=l) (r:=k) (d:=d) (g:=g)) := by
  intro a b he
  have hh (i : Fin k) : point (w:=w) (l:=l) a i = point b i := by
    have hx : point (w:=w) (l:=l) a i ∈ coreSet b :=
      he ▸ (show point (w:=w) (l:=l) a i ∈ coreSet a from mem_image_of_mem _ (mem_univ i))
    obtain ⟨j,_,hj⟩ := mem_image.mp hx
    have hi : j = i := congrArg (fun p => p.1.1) (Sum.inr.inj hj)
    subst j
    exact hj.symm
  exact Prod.ext (pools_inj fun i => congrArg Prod.fst (Sum.inr.inj (hh i)))
    (funext fun i => congrArg Prod.snd (Sum.inr.inj (hh i)))

def address (w l : ℕ) (x : I × Core k d g) : Finset (I × Var k d g w l) :=
  (coreSet x.2).image (Prod.mk x.1)

omit [Fintype I] in
theorem address_inj (hk : 0 < k) :
    Function.Injective (address (I:=I) (k:=k) (d:=d) (g:=g) w l) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ he
  have h : (i,point (w:=w) (l:=l) a ⟨0,hk⟩) ∈ address w l (j,b) := by
    rw [← he]
    exact mem_image.mpr ⟨_,mem_image_of_mem _ (mem_univ _),rfl⟩
  obtain ⟨u,_,hu⟩ := mem_image.mp h
  have hij : j = i := congrArg Prod.fst hu
  subst j
  have hh : (coreSet a : Zeros k d g w l) = coreSet b := by
    ext v
    have he' := (Finset.ext_iff.mp he) (i,v)
    simpa [address] using he'
  rw [core_inj hh]

def unlisted (L : Finset (Finset (I × Var k d g w l))) :=
  univ.filter fun x : I × Core k d g => address w l x ∉ L

theorem unlisted_size (hk : 0 < k) (L : Finset (Finset (I × Var k d g w l))) :
    Fintype.card I * Fintype.card (Core k d g) ≤ (unlisted L).card + L.card := by
  let B := (unlisted L)ᶜ
  have he : B.image (address w l) ⊆ L := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    simpa [B,unlisted] using hx
  have hh := card_le_card he
  rw [card_image_of_injective _ (address_inj hk)] at hh
  have ha := card_add_card_compl (unlisted L)
  rw [Fintype.card_prod] at ha
  rw [← ha]
  exact Nat.add_le_add_left hh _

theorem outside_mem {J : Type} {A : Finset J} {f : J → Finset V} {j : J}
    {L : Finset (Finset V)} : j ∈ outside A f L ↔ j ∈ A ∧ f j ∉ L :=
  mem_filter

theorem outside_eq (L : Finset (Finset (I × Var k d g w l))) (x : Sample I k d g w l) :
    outside (slots x) (wire x) L =
      tagged (fun i => survives (rows (unlisted L) i) (x i)) := by
  ext ⟨i,j⟩
  rw [outside_mem,slots_mem,tagged_mem,wire]
  dsimp only
  cases he : x i with
  | inr _ => simp [live,survives]
  | inl s =>
    rw [live,survives,mem_filter,row_mem,unlisted,mem_filter]
    simp only [mem_univ,true_and,cores,address]

end
end Robust.Explicit
