import BarrierDelete

/-!
# Concrete core and auxiliary block at each sampling scale
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}

def extras (n k s : ℕ) (p z : ℝ) := Ico n (n+countAux k s p z)

theorem build (hk : s+2 ≤ k) (hp : 0 < p) (ht : 3*p/4 ≤ t) (ht' : t ≤ p) (hu : p ≤ 1)
    (ha : 0 < a) (hs : 4*a ≤ p) (hz : 4 ≤ z) (hn : a*n = z^2*k) :
    Scale (range n) (extras n k s p z) k s p t a z := by
  have hd : Disjoint (range n) (extras n k s p z) := by
    rw [disjoint_left]
    exact fun v hv h => (mem_range.mp hv).not_ge (mem_Ico.mp h).1
  exact scale ⟨hd,hk,hp,ht,ht',hu⟩ ha hs hz (by rwa [card_range]) (by
    rw [extras,Nat.card_Ico,Nat.add_sub_cancel_left])

theorem Scale.heavy (g : Scale W D k s p t a z) (hq : 0 < q) (hq' : q ≤ a)
    (hw : 2*k ≤ q*W.card) : Heavy q (q*(W ∪ D).card/4) (family W D k s) := by
  have ht : q ≤ 1 := by linarith [g.slack,g.unit]
  intro G hg
  apply le_trans _ (lower_bill hq.le ht g.step W D G hg)
  rw [card_union_of_disjoint g.sep,Nat.cast_add]
  have hd : (D.card:ℝ) ≤ W.card := by exact_mod_cast g.aux
  linarith [mul_le_mul_of_nonneg_left hd hq.le]

theorem Scale.cover (g : Scale W D k s p t a z) (hq : 0 ≤ q) :
    ∃ G, Covers G (family W D k s) ∧ bill q G ≤ q*W.card := by
  let L := W.filter fun v => ∃ E ∈ family W D k s, v ∈ E
  let G := L.image fun v => ({v} : Finset V)
  have hw : Legal (family W D k s) D := by
    have hs := g.step
    rw [clear,disjoint_iff_inter_eq_empty.mp g.sep.symm,card_empty];omega
  refine ⟨G,⟨?_,?_⟩,?_⟩
  · intro E he
    obtain ⟨v,hv,hD⟩ := not_subset.mp (hw E he)
    have hv' := mem_union.mp ((rank g.step W D _ he).2.1 hv)
    exact ⟨{v},mem_image.mpr ⟨v,mem_filter.mpr
      ⟨hv'.resolve_right hD,E,he,hv⟩,rfl⟩,singleton_subset_iff.mpr hv⟩
  · intro F hf
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
    obtain ⟨E,he,hh⟩ := (mem_filter.mp hv).2
    exact ⟨singleton_nonempty _,E,he,singleton_subset_iff.mpr hh⟩
  · rw [bill_sum]
    calc
      _ = ∑ _ ∈ G, q := by
        apply sum_congr rfl
        intro F hf
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
        rw [card_singleton,pow_one]
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,mul_comm]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
          (card_image_le.trans (card_le_card (filter_subset _ _)))) hq

end
end Flagship.Containers.Routing.RatioBound.Barrier
