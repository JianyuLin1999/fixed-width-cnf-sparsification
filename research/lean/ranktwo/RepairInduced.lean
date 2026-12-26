import RepairPlan

/-!
# Locality of edit cost and positive cost drops
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z L θ δ T K ε η μ τ : ℝ}

def Agrees (H G : Graph V) (W : Finset V) :=
  ∀ i ∈ W, ∀ j ∈ W, ({i,j} : Finset V) ∈ H ↔ ({i,j} : Finset V) ∈ G

theorem Agrees.sub (h : Agrees H G W) (hu : U ⊆ W) : Agrees H G U :=
  fun i hi j hj => h i (hu hi) j (hu hj)

theorem Agrees.symm (h : Agrees H G W) : Agrees G H W :=
  fun i hi j hj => (h i hi j hj).symm

theorem Agrees.free (h : Agrees H G W) (hf : Free H W) : Free G W := by
  intro i hi
  simpa using mt (h i hi i hi).mpr (by simpa using hf i hi)

theorem Agrees.links_eq (h : Agrees H G W) (ha : A ⊆ W) (hb : B ⊆ W) (w : V → ℝ) :
    links H w A B = links G w A B := by
  refine sum_congr rfl fun i hi => ?_
  have he : adj H B i = adj G B i := by
    ext j
    simp only [adj_mem]
    exact and_congr_right fun hj => h i (ha hi) j (hb hj)
  simp only [deg,he]

theorem Layout.induced (p : Layout H w W e) (h : Agrees H G W) : Layout G w W e := by
  induction p with
  | clear A hf =>
    rw [h.links_eq Subset.rfl Subset.rfl]
    exact .clear _ (h.free hf)
  | block A B hd hf =>
    have ha : A ⊆ A ∪ B := subset_union_left
    have hb : B ⊆ A ∪ B := subset_union_right
    rw [offer,h.links_eq ha ha,h.links_eq hb hb,h.links_eq ha hb]
    exact .block _ _ hd (h.free hf)
  | join hd _ _ ia ib =>
    rw [h.links_eq subset_union_left subset_union_right]
    exact .join hd (ia (h.sub subset_union_left)) (ib (h.sub subset_union_right))
  | erase A hd _ ib => exact .erase A hd (ib (h.sub subset_union_right))

theorem rho_outside (H : Graph V) (w : V → ℝ) (W S : Finset V) :
    rho (outside H S) w (W \ S) = rho H w (W \ S) := by
  have h : Agrees H (outside H S) (W \ S) := by
    intro i hi j hj
    simp [outside, (mem_sdiff.mp hi).2,(mem_sdiff.mp hj)]
  exact congrArg sInf (Set.ext fun _ => ⟨fun p => Layout.induced p h.symm,fun p => Layout.induced p h⟩)

def drop (H : Graph V) (w : V → ℝ) (W S : Finset V) :=
  max (rho H w W - rho H w (W \ S)) 0

theorem drop_le (hw : ∀ i, 0 < w i) (H : Graph V) (hs : S ⊆ W) :
    drop H w W S ≤ vol w S := max_le (rho_erase hw H hs) (vol_nn hw S)

theorem drop_nn (H : Graph V) (w : V → ℝ) (W S : Finset V) :
    0 ≤ drop H w W S := le_max_right _ _

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
