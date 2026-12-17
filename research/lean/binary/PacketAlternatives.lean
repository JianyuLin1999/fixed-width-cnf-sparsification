import PacketLines

/-!
# A dichotomy for arbitrary prescribed destinations
-/
namespace Flagship.Folded
open Finset Filter Function Polynomial
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w : ℕ}


variable [Fact p.Prime] {γ : ZMod p}

open Binary
variable {M R : ℕ} {D : Finset (ZMod p)}
  {Z : Fin M → Finset (Point p K)} {e : Fin h → Point p K}
  {A : Finset (Fin h)} {U : Finset (Fin M)}

variable {f : Fin h → Fin m × Fin h} {i : Fin m}

omit [Fact p.Prime] in
theorem Mix.nonempty (hm : Mix D K h t u) : 0 < D.card := by
  obtain ⟨I,_,_,_,hi,_,_,hj,_,hJ,_⟩ := hm.split
  exact ((Nat.zero_le _).trans_lt hJ).trans_le (hj ▸ card_le_card hi)

theorem Base.external (ha : Base Z D e t u a) (hh : 0 < h) (hc : 3*h ≤ t*A.card)
    (hr : 0 < R) (hR : t*(K*D.card)*(2*D.card) ≤ R)
    (f : Fin h → Fin m × Fin h) :
    (∃ S ⊆ A, h ≤ t*S.card ∧ (S.image f).card ≤ R*p) ∨
    ∃ E : Finset (Fin M), E.card ≤ 2^R * p^K ∧ ∀ b ∉ E, ∀ T : Finset (Atom p K m),
      T.card ≤ K*D.card → ¬ A ∩ letters D Z e b ⊆ T.biUnion (prelines D e f) := by
  let Y := prelines D e f
  obtain ⟨H,hH,B,hB,hcover⟩ := pack_joint hr (Nat.mul_pos hh ha.mix.nonempty)
    (prelines_total D e f)
  let S := A ∩ H.biUnion Y
  by_cases hs : h ≤ t*S.card
  · left
    refine ⟨S,inter_subset_left,hs,?_⟩
    have hu : S.image f ⊆ H.biUnion (fun x => (Y x).image f) := by
      intro y hy
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      obtain ⟨x,hx,hv⟩ := mem_biUnion.mp (mem_inter.mp hv).2
      exact mem_biUnion.mpr ⟨x,hx,mem_image_of_mem _ hv⟩
    exact (card_le_card hu).trans ((card_biUnion_le_card_mul _ _ p
      (fun _ _ => prelines_price ha.embed _ _ _)).trans (Nat.mul_le_mul_right _ hH))
  right
  let C := univ.filter fun I : Finset (Fin R) => I.card ≤ K*D.card
  let P := fun I : Finset (Fin R) => (A \ S) \ I.biUnion B
  have hp : ∀ I ∈ C, h ≤ t*(P I).card := by
    intro I hI
    have hh' := small_union (mem_filter.mp hI).2 hB hr hR
    have h₁ := Nat.mul_le_mul_left t (card_le_card_sdiff_add_card (s:=A) (t:=S))
    have h₂ := Nat.mul_le_mul_left t
      (card_le_card_sdiff_add_card (s:=A \ S) (t:=I.biUnion B))
    rw [Nat.mul_add] at h₁ h₂
    unfold P
    omega
  let E := C.biUnion fun I => avoids (letters D Z e) (P I)
  have hsize : C.card ≤ 2^R := (card_le_univ C).trans_eq
    (by rw [Fintype.card_finset,Fintype.card_fin])
  refine ⟨E, (card_biUnion_le_card_mul C _ _ (fun I hi => ha.avoid (hp I hi))).trans
    (Nat.mul_le_mul_right _ hsize), ?_⟩
  intro b hb T ht hsub
  obtain ⟨I,hi,hcov⟩ := hcover T
  apply hb
  refine mem_biUnion.mpr ⟨I,mem_filter.mpr ⟨mem_univ _,hi.trans ht⟩,
    mem_filter.mpr ⟨mem_univ _,disjoint_left.mpr ?_⟩⟩
  intro v hv hv'
  obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
  obtain ⟨hv,hn'⟩ := mem_sdiff.mp hv
  have h := hcov (hsub (mem_inter.mpr ⟨hv,hv'⟩))
  exact hn' (mem_inter.mpr ⟨hv,(mem_union.mp h).resolve_right hn⟩)


end
end Flagship.Folded
