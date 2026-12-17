import PackHeavy
import PacketInternal

/-!
# Testing external targets via finitely many directions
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

abbrev Atom (p K m : ℕ) := Fin m × ZMod p × Point p K

def shadows (D : Finset (ZMod p)) (i : Fin m) (z : Point p K) : Finset (Atom p K m) :=
  D.image fun j => (i,j,label j z)

def prelines (D : Finset (ZMod p)) (e : Fin h → Point p K)
    (f : Fin h → Fin m × Fin h) (x : Atom p K m) :=
  univ.filter fun v => x ∈ shadows D (f v).1 (e (f v).2)

theorem prelines_total (D : Finset (ZMod p)) (e : Fin h → Point p K)
    (f : Fin h → Fin m × Fin h) :
    ∑ x, (prelines D e f x).card ≤ h*D.card := by
  let g := fun v => shadows D (f v).1 (e (f v).2)
  have he := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ) (t := univ)
    (fun v x => x ∈ g v)
  refine he.symm.trans_le ?_
  have he' (v : Fin h) : bipartiteAbove (fun v x => x ∈ g v) univ v = g v := by
    ext x
    simp [bipartiteAbove]
  simp only [he']
  exact (sum_le_card_nsmul _ _ D.card (fun _ _ => card_image_le)).trans_eq
    (by rw [smul_eq_mul,card_univ,Fintype.card_fin])

theorem line_properties {v : Fin h} {x : Atom p K m} (hv : v ∈ prelines D e f x) :
    (f v).1 = x.1 ∧ label x.2.1 (e (f v).2) = x.2.2 := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_filter.mp hv).2
  exact ⟨rfl,rfl⟩

theorem prelines_price (he : Injective e) (D : Finset (ZMod p))
    (f : Fin h → Fin m × Fin h) (x : Atom p K m) :
    ((prelines D e f x).image f).card ≤ p := by
  by_cases hs : (prelines D e f x).Nonempty
  · obtain ⟨u,hu⟩ := hs
    refine le_trans ?_ (line_size x.2.1 (e (f u).2)).le
    apply card_le_card_of_injOn (fun y => e y.2)
    · intro y hy
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      exact line_mem.mpr ((line_properties hv).2.trans (line_properties hu).2.symm)
    intro y hy z hz heq
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact Prod.ext ((line_properties hv).1.trans (line_properties hw).1.symm) (he heq)
  simp [not_nonempty_iff_eq_empty.mp hs]

theorem to_prelines {z : Point p K} {v : Fin h} (he : (f v).1 = i)
    (hv : e (f v).2 ∈ packet D z) :
    v ∈ (shadows D i z).biUnion (prelines D e f) := by
  obtain ⟨j,hj,hv⟩ := packet_mem.mp hv
  refine mem_biUnion.mpr ⟨(i,j,label j z),mem_image_of_mem _ hj,?_⟩
  exact mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨j,hj,by simp [he,hv]⟩⟩


end
end Flagship.Folded
