import PairWeighted
import PeakBoxes
import ConfidenceSum

/-!
# Two-part instances and disjoint unions
-/
namespace Flagship.Containers.Routing.Pair
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H : Graph V} {L R A B W : Finset V}
variable {w : V → ℝ} {t T : ℝ}
variable {U : Finset V} {G : Graph V} {p q x δ : ℝ} {n m j : ℕ}
open Precision Profile Real
open scoped FinsetFamily

def Bip (H : Graph V) (W : Finset V) : Prop :=
  ∃ L R, W = L ∪ R ∧ Cross H L R

theorem Bip.base (h : Bip H W) : Based H W := by
  obtain ⟨L,R,rfl,h⟩ := h
  intro E he
  obtain ⟨i,hi,j,hj,rfl⟩ := h.2 E he
  exact ⟨insert_nonempty _ _,insert_subset (mem_union_left _ hi)
    (singleton_subset_iff.mpr (mem_union_right _ hj))⟩

theorem Bip.join (h : Bip H W) (h' : Bip G U) (hd : Disjoint W U) :
    Bip (H ∪ G) (W ∪ U) := by
  obtain ⟨L,R,rfl,h⟩ := h
  obtain ⟨A,B,rfl,h'⟩ := h'
  refine ⟨L ∪ A,R ∪ B,by ac_rfl,?_,?_⟩
  · rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨h.1,hd.mono subset_union_left subset_union_right⟩,
      hd.symm.mono subset_union_left subset_union_right,h'.1⟩
  intro E he
  rcases mem_union.mp he with he|he
  · obtain ⟨i,hi,j,hj,rfl⟩ := h.2 E he
    exact ⟨i,mem_union_left _ hi,j,mem_union_left _ hj,rfl⟩
  obtain ⟨i,hi,j,hj,rfl⟩ := h'.2 E he
  exact ⟨i,mem_union_right _ hi,j,mem_union_right _ hj,rfl⟩

theorem complete (hd : Disjoint L R) : Bip (singles L ⊻ singles R) (L ∪ R) := by
  refine ⟨L,R,rfl,hd,?_⟩
  intro E he
  obtain ⟨X,hx,Y,hy,rfl⟩ := mem_sups.mp he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact ⟨i,hi,j,hj,by simp [sup_eq_union]⟩

theorem sampling (h : Bip H W) (hq : 0 < q) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hc : Costly H (fun _ => q) T) :
    coin W p (okay H) ≤ exp (-(rateCurve 2 (p/q)*T)) := by
  obtain ⟨L,R,rfl,h⟩ := h
  exact (ordinary hq hp hp' H _).trans (bipartite h (fun _ => hq) (div_nonneg hp hq.le) hc)

end
end Flagship.Containers.Routing.Pair
