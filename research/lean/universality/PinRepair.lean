import PinSecond

/-!
# Repair without using prescribed sites
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

namespace Pin
variable {Z X Y : Finset (Fin n)} {A₀ B₀ : Finset (Fin m)} {K L M c : ℕ} {Λ Γ : Finset (Host n)} {G₀ : Host n} {e : Fin n → Fin m}

variable {M₀ N₀ R₀ Q₀ : Host n}

theorem keep_sites (hm : Z ⊆ holes M₀) (hn : Z ⊆ holes N₀)
    (hr : R₀ ⊆ M₀) (hq : Q₀ ⊆ N₀) : Z ⊆ holes (R₀ ∪ Q₀) := by
  intro v hv
  refine mem_sdiff.mpr ⟨mem_univ _,fun hu => ?_⟩
  obtain ⟨E,hE,hv'⟩ := mem_biUnion.mp hu
  rcases mem_union.mp hE with h|h
  · exact (mem_sdiff.mp (hm hv)).2 (supported (hr h) hv')
  exact (mem_sdiff.mp (hn hv)).2 (supported (hq h) hv')

theorem repair {M N : Host n} (hd : 0 < d) (hm : m + t * d = n)
    (h : Tiles G d M) (h' : Tiles G d N) (hh : Disjoint (holes N) T)
    (hz : Z ⊆ holes M) (hz' : Z ⊆ holes N)
    (ht : T.card ≤ t) (hs : (holes M).card + T.card * d * d ≤ m) :
    ∃ W, Z ⊆ W ∧ available G d W ∧ W.card = m ∧ Disjoint W T ∧
      (W \ holes M).card + (holes M).card ≤ m + T.card * d := by
  let Q := hits N T
  let L := M \ hits M (vertices Q)
  have hq : Tiles G d Q := h'.sub (filter_subset ..)
  have hb : Q.card ≤ T.card := hits_size h'.1 T
  have hv : (vertices Q).card ≤ T.card * d := by
    rw [volume hq.1]
    exact Nat.mul_le_mul_right _ hb
  have hh' : (hits M (vertices Q)).card ≤ T.card * d :=
    (hits_size h.1 _).trans hv
  have hg : t ≤ L.card := by
    have hm' := holes_size h.1
    have hk : M.card ≤ L.card + T.card * d :=
      card_le_card_sdiff_add_card.trans (Nat.add_le_add_left hh' _)
    have h' := Nat.mul_le_mul_right d hk
    rw [add_mul] at h'
    exact Nat.le_of_mul_le_mul_right (by omega) hd
  obtain ⟨R,hr⟩ := powersetCard_nonempty.mpr ((Nat.sub_le t Q.card).trans hg)
  obtain ⟨hs',he⟩ := mem_powersetCard.mp hr
  have hr' : R ⊆ M := hs'.trans sdiff_subset
  have hj : Disjoint (vertices R) (vertices Q) := leftover_disjoint hs'
  have ht' := (h.sub hr').join hq hj
  have hc : Disjoint R Q := by
    refine disjoint_left.mpr fun E he he' => ?_
    obtain ⟨v,hv⟩ := card_pos.mp (hd.trans_eq (h.1.1 _ (hr' he)).symm)
    exact disjoint_left.mp hj (supported he hv) (supported he' hv)
  have hw : (holes (R ∪ Q)).card = m := by
    have ha := holes_size ht'.1
    rw [card_union_of_disjoint hc,he,Nat.sub_add_cancel (hb.trans ht)] at ha
    omega
  refine ⟨holes (R ∪ Q),?_,⟨_,ht',rfl⟩,hw,?_,?_⟩
  · exact keep_sites hz hz' hr' (filter_subset ..)
  · refine disjoint_left.mpr fun x hx hy => ?_
    apply (Finset.mem_sdiff.mp hx).2
    rw [union_vertices]
    exact mem_union_right _ (hits_cover hh hy)
  have hl := missing_bound hr' Q
  rw [hw] at hl
  exact hl.trans (Nat.add_le_add_left hv _)

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
