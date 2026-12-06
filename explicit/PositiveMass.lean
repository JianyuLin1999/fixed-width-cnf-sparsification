import PositiveLift
import SignedTransverse
import SpectralFiber

namespace ExplicitCNF.Signed
open Finset Phase9.LocalBarrier
open scoped Classical
variable {X F : Type*} [Fintype X] [Fintype F] [Field F] [DecidableEq X] [DecidableEq F]

theorem row_density (x : X ↪ F) {r : ℕ} (ks : r+1≤Fintype.card X)
    (K : Finset (Finset (X×F)))
    (trans : (level (V:=X×F) r).card ≤ 48*(r+1)*(transverseHit K r).card) :
    ((univ : Finset X).powersetCard r).card * Fintype.card (Fin (r+1) → F)
      ≤ 48*(r+1)*(∑ I ∈ (univ : Finset X).powersetCard r, (rowEvent (k:=r+1) x K I).card) := by
  classical
  let J := (univ : Finset X).powersetCard r
  let U := J ×ˢ (univ : Finset (Fin (r+1) → F))
  let q (z : Finset X × (Fin (r+1) → F)) := rowPoints x z.1 z.2
  let L := level (V:=X×F) r
  let T := transverseHit K r
  let p := Fintype.card F
  have lev : ∀ z∈U, q z ∈ L := by
    intro z hz
    exact mem_powersetCard.mpr ⟨subset_univ _,
      (size_rowPoints x z.1 z.2).trans (mem_powersetCard.mp (mem_product.mp hz).1).2⟩
  have cardU : U.card = J.card * Fintype.card (Fin (r+1) → F) := by simp [U]
  have small (e) (he : e ∈ L) : (U.filter (fun z => q z=e)).card ≤ p := by
    have ec := (mem_powersetCard.mp he).2
    apply le_trans (card_le_card_of_injOn (fun z => graph x z.2)
       (t:=cyl (letters (k:=r+1) x) e) ?_ ?_)
    · simpa [p,ec] using polynomial_cylinder (k:=r+1) x ks e (by omega)
    · intro z hz
      obtain ⟨_,eq⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_image.mpr ⟨z.2,mem_univ _,rfl⟩,eq ▸ rowPoints_subset x z.1 z.2⟩
    · intro u hu v hv eq
      apply Prod.ext
      · exact (col_rowPoints x u.1 u.2).symm.trans
          ((congrArg (Finset.image Prod.fst) ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)).trans
            (col_rowPoints x v.1 v.2))
      · exact graph_inj x ks eq
  have all : J.card * Fintype.card (Fin (r+1) → F) ≤ L.card*p := by
    rw [←cardU, ←filter_true_of_mem lev, ←sum_card_fiberwise_eq_card_filter U L q]
    simpa using sum_le_sum small
  have big (e) (he : e ∈ T) : p ≤ (U.filter (fun z => q z=e)).card := by
    obtain ⟨hb,nh⟩ := mem_filter.mp he
    obtain ⟨hl,_⟩ := mem_filter.mp hb
    have ec := (mem_powersetCard.mp hl).2
    let I := e.image Prod.fst
    have ie : I.card = r := (card_image_of_injOn (by
      intro a ha b hb eq
      by_contra ne
      exact nh ⟨a,ha,b,hb,eq,ne⟩)).trans ec
    have get (c : X) (hc : c∈I) : ∃ y : F, (c,y)∈e := by
      obtain ⟨⟨c',y⟩,hy,eq⟩ := mem_image.mp hc
      exact eq ▸ ⟨y,hy⟩
    let y (c : X) := if hc : c∈I then (get c hc).choose else 0
    have ok (c) (hc : c ∈ I) : (c,y c)∈e := by simpa [y,hc] using (get c hc).choose_spec
    apply (ExplicitSpectrum.fiber_lower (k:=r+1) x I (by omega) (by omega) y).trans
    apply card_le_card_of_injOn (fun f => (I,f))
    · intro f hf
      have ev := (mem_filter.mp hf).2
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,ie⟩,mem_univ _⟩,?_⟩
      apply eq_of_subset_of_card_le
      · intro z hz
        obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
        simpa only [ev c hc] using ok c hc
      · simp only [q,size_rowPoints,ie,ec,le_refl]
    · exact fun _ _ _ _ eq => congrArg Prod.snd eq
  have sub : U.filter (fun z => q z∈T) ⊆ U.filter (fun z => ¬avoids K (q z)) := by
    intro z hz
    obtain ⟨hu,he⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hu,(mem_filter.mp (mem_filter.mp he).1).2⟩
  have hit : T.card*p ≤ ∑ I∈J,(rowEvent (k:=r+1) x K I).card := by
    calc
      T.card*p = ∑ _e∈T,p := by simp
      _ ≤ _ := sum_le_sum big
      _ = (U.filter (fun z => q z ∈ T)).card := sum_card_fiberwise_eq_card_filter U T q
      _ ≤ (U.filter (fun z => ¬avoids K (q z))).card := card_le_card sub
      _ = _ := by simp only [card_filter, U, sum_product, rowEvent, q]
  calc
    _ ≤ L.card*p := all
    _ ≤ (48*(r+1)*T.card)*p := Nat.mul_le_mul_right _ trans
    _ = 48*(r+1)*(T.card*p) := Nat.mul_assoc .. 
    _ ≤ _ := Nat.mul_le_mul_left _ hit

#print axioms row_density
end ExplicitCNF.Signed
